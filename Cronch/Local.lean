/-
The goals an answer cites that the file already proves: found by their statements among the file's
own theorems, imports included, so a node sends only the proofs the file lacks.
-/
module

public meta import Lean
public meta import LeanExport.Parse
public import Cronch.Answer

public meta section

open Lean Meta

namespace Cronch

/-- The names learned by reading the answer's `a` beside the file's `b`, and then every constant
that taught beside its own: a definition's type and value, an inductive's type and constructors
(`Monoid` and `MulOneClass` have the same type), anything else's type. None if any differs. -/
partial def matchAll (env : Environment) (exported : LeanExport.ExportedEnv)
    (names : Std.HashMap Name Name) (a b : Expr) : Option (Std.HashMap Name Name) := do
  let mut m ← matchNames env exported names {} a b
  let mut done : NameSet := {}
  let mut todo := m.toList
  while !todo.isEmpty do
    let (x, y) := todo.head!
    todo := todo.tail!
    if done.contains x then continue
    done := done.insert x
    let some c := exported.constMap[x]? | none
    let some d := env.find? y | none
    let before := m
    if c.levelParams.length != d.levelParams.length then none
    m ← matchNames env exported names m c.type d.type
    match c, d with
    | .defnInfo v, .defnInfo w => m ← matchNames env exported names m v.value w.value
    -- Composition writes a proof cited by value as a definition: its statement is enough.
    | .defnInfo _, .thmInfo _ => pure ()
    | .defnInfo _, _ | _, .defnInfo _ => none
    | .inductInfo v, .inductInfo w =>
      if v.ctors.length != w.ctors.length then none
      for (k, l) in v.ctors.zip w.ctors do
        match knownName env names m k with
        | some l' => if l' != l then none
        | none => m := m.insert k l
    | .inductInfo _, _ | _, .inductInfo _ => none
    | _, _ => pure ()
    todo := (m.toList.filter fun (k, _) => !before.contains k) ++ todo
  return m

/-- What a statement and its translation share, read without walking it: how many hypotheses it
has, and how many arguments its conclusion's head takes. -/
def outline : Expr → (hypotheses : Nat := 0) → Nat × Nat
  | .forallE _ _ b _, k => outline b (k + 1)
  | .mdata _ b, k => outline b k
  | e, k => (k, e.getAppNumArgs)

/-- Whether the file's theorem `d` states what the answer's goal `c` does, so that `placement` puts
`c` at it: read beside each other, and then compared with their universe parameters in order.
`Option.map₂_comm._proof_1_1` is `Option.map₂_comm` with its universes in another order, so it can't
stand for it. -/
def states (env : Environment) (exported : LeanExport.ExportedEnv) (names : Std.HashMap Name Name)
    (c : ConstantInfo) (d : TheoremVal) : Bool :=
  c.levelParams.length == d.levelParams.length &&
    match matchAll env exported names c.type d.type with
    | some m => sameIn env c.levelParams d.levelParams
        (renameExpr (fun n => (knownName env names m n).getD n) c.type) d.type
    | none => false

/-- The lemma that unfolds a definition of the file and says what the answer's goal `c` does, if
there is one: `rw [foo]` uses `foo.eq_1`, which Lean makes when it is first asked for. -/
def unfolding (exported : LeanExport.ExportedEnv) (names : Std.HashMap Name Name)
    (c : ConstantInfo) : MetaM (Option Name) := do
  let some (_, lhs, _) := c.type.getForallBody.eq? | return none
  let .const f _ := lhs.getAppFn | return none
  let some f := knownName (← getEnv) names {} f | return none
  let lemmas := ((← getEqnsFor? f).getD #[]) ++ (← getUnfoldEqnFor? f (nonRec := true)).toArray
  let env ← getEnv
  return lemmas.find? fun n => match env.find? n with
    | some (.thmInfo v) => states env exported names c v
    | _ => false

/-- For each of `goals`, axioms of `exported`, a theorem of the file with its statement, if there
is one that doesn't rest on `sorry`. One walk of the file's theorems: on Mathlib that is half a
million, so each is compared only with the goals of its outline. -/
def findLocal (exported : LeanExport.ExportedEnv) (names : Std.HashMap Name Name)
    (goals : Array Name) : CoreM (Std.HashMap Name Name) := do
  let env ← readEnv
  let own ← getEnv
  -- An import's theorem is read with its proof, or one that rests on `sorry` would look proved.
  let axioms (n : Name) : CoreM (Array Name) := do
    match (← privateImports.get).filter fun e => own.header.isModule && e.contains n with
    | some e => withEnv e (collectAxioms n)
    | none => collectAxioms n
  let goals := goals.filterMap fun g => exported.constMap[g]?.map fun c => (g, c)
  let mut outlined : Std.HashMap (Nat × Nat) (Array (Name × ConstantInfo)) := {}
  for (g, c) in goals do
    outlined := outlined.alter (outline c.type) fun at? => some ((at?.getD #[]).push (g, c))
  let candidates := env.constants.fold (init := (#[] : Array (Name × Name))) fun out n d =>
    match d with
    | .thmInfo v => (outlined.getD (outline v.type) #[]).foldl (init := out) fun out (g, c) =>
      if states env exported names c v then out.push (g, n) else out
    | _ => out
  let mut found : Std.HashMap Name Name := {}
  -- One the file sees first: one it doesn't has to be copied (`copyHidden`).
  let (seen, hidden) := candidates.partition fun (_, n) => own.contains n
  for (g, n) in seen ++ hidden do
    if found.contains g then continue
    unless (← axioms n).contains ``sorryAx do found := found.insert g n
  for (g, c) in goals do
    unless found.contains g do
      if let some n ← (unfolding exported names c).run' then found := found.insert g n
  return found

/-- `type`, a statement in the answer's names, as Lean prints it in the file's. -/
def shown (names : Std.HashMap Name Name) (type : Expr) : CoreM String := do
  let type := type.replace fun
    | .const n us => names[n]?.map (.const · us)
    | _ => none
  return (← (ppExpr type).run').pretty

/-- The node's answer to `goal`, written to `dir`: its own proof, and one of each goal that proof
cites that no theorem of the file proves, and so on. `first` is `goal`'s own, asked for already. A cited goal the file proves is a line
`<goal> <theorem>` of `dir/local`, the theorem as `nameJson` writes it. None if every goal has a
proof, or else the reason of the first that has none, with the statement still to prove. -/
def askOnly (goal : String) (objects dir first : System.FilePath) (summary : Json) :
    CoreM (Option String) := do
  let compose := cronch.compose.get (← getOptions)
  let language := (summary.getObjValD "language").getStr?.toOption.getD ""
  IO.FS.withTempDir fun tmp => do
    let all := tmp / "answer"
    IO.FS.createDirAll all
    let mut names ← fileNames summary
    let mut pairs : List String := []
    let mut lines : List String := []
    let mut asked : List String := []
    let mut todo := [goal]
    -- What each cited goal says, for the warning.
    let mut says : Std.HashMap String String := {}
    while !todo.isEmpty do
      let g := todo.head!
      todo := todo.tail!
      if asked.contains g then
        -- Cited again: its pair goes before every pair that cites it.
        let (its, rest) := pairs.partition (·.endsWith s!" {g}")
        pairs := its ++ rest
        continue
      asked := g :: asked
      -- Objects already fetched are local to the next ask.
      let one := if g == goal then first else tmp / s!"one-{asked.length}"
      for e in ← objects.readDir do
        unless ← (all / e.fileName).pathExists do
          IO.FS.writeBinFile (all / e.fileName) (← IO.FS.readBinFile e.path)
      if let some why ← if g == goal then pure none else ask g all one "one" then
        return some s!"{why}\nits answer cites a lemma this file doesn't prove: {says.getD g g}\n{goalPage g}"
      for e in ← one.readDir do
        if e.fileName != "pairs" then
          IO.FS.writeBinFile (all / e.fileName) (← IO.FS.readBinFile e.path)
      let pair := (← IO.FS.readFile (one / "pairs")).trimAscii.toString
      pairs := pair :: pairs
      IO.FS.writeFile (tmp / "pairs") (pair ++ "\n")
      let out ← IO.Process.output {
        cmd := compose
        args := #[Lean.versionString, Lean.githash, language, all.toString,
          (tmp / "pairs").toString, (tmp / "formed").toString, ← exportFormat] }
      if out.exitCode != 0 then throwError "cronch: {compose} failed: {out.stderr}"
      let answer ← IO.ofExcept (Json.parse out.stdout)
      let .ok formed := answer.getObjValAs? String "formed"
        | throwError "cronch: composing {pair} refused: {answer.getObjValD "refused"}"
      let cites := (answer.getObjValAs? (Array String) "open").toOption.getD #[]
      let exported ← IO.FS.withFile (tmp / "formed" / formed) .read fun h =>
        LeanExport.parseStream (.ofHandle h)
      names := (← learnNames exported names).fold (·.insert) names
      let missing := cites.filter fun c => !names.contains (Name.mkSimple c)
      let found ← findLocal exported names (missing.map Name.mkSimple)
      for c in missing do
        match found[Name.mkSimple c]? with
        | some n =>
          names := names.insert (Name.mkSimple c) n
          lines := s!"{c} {nameJson n}" :: lines
        | none =>
          todo := c :: todo
          if let some d := exported.constMap[Name.mkSimple c]? then
            says := says.insert c (← shown names d.type)
    let kept := tmp / "kept"
    IO.FS.createDirAll kept
    for e in ← all.readDir do
      unless ← (objects / e.fileName).pathExists do
        IO.FS.writeBinFile (kept / e.fileName) (← IO.FS.readBinFile e.path)
    IO.FS.writeFile (kept / "pairs") (String.join (pairs.map (· ++ "\n")))
    IO.FS.writeFile (kept / "local") (String.join (lines.map (· ++ "\n")))
    -- Beside `dir`, then renamed, so a build never sees half an answer.
    let part := dir.withExtension "part"
    if ← part.pathExists then IO.FS.removeDirAll part
    IO.FS.createDirAll part
    for e in ← kept.readDir do
      IO.FS.writeBinFile (part / e.fileName) (← IO.FS.readBinFile e.path)
    IO.FS.rename part dir
    return none

end Cronch
