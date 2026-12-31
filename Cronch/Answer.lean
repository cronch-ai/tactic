/-
The answer to a goal: asked of a node, kept in `.cronch/answers/<goal>`, and checked by Lean's
kernel in the file's own environment before it closes anything.
-/
module

public meta import Lean
public meta import LeanExport.Parse
public import Cronch.Goal
public import Cronch.Compile

public meta section

open Lean Meta

namespace Cronch

/-- The page of a goal. -/
def goalPage (cid : String) : String := s!"https://cronch.org/goals/{cid}"

register_option cronch.ask : Bool := {
  defValue := true
  descr := "Whether `cronch` may ask a node about a goal, which tells the node the goal"
}

register_option cronch.pull : Bool := {
  defValue := false
  descr := "Whether `cronch` asks the node outside the editor too. A build doesn't: it reads only \
    `cronch.answers`"
}

register_option cronch.node : String := {
  defValue := "https://node.cronch.org/"
  descr := "The node `cronch` asks"
}

register_option cronch.answers : String := {
  defValue := ".cronch/answers"
  descr := "The directory of answers, one directory per goal, named by its CID"
}

register_option cronch.helper : String := {
  defValue := "cronch"
  descr := "This package's `cronch` binary (helper/), by path or by name on PATH"
}

register_option cronch.compose : String := {
  defValue := "cronch-compose"
  descr := "The protocol's `cronch-compose` binary, by path or by name on PATH"
}

/-- Whether this run of the tactic may ask the node: in the editor, or with `cronch.pull`. -/
def mayAsk : CoreM Bool := do
  let o ← getOptions
  return cronch.ask.get o && (cronch.pull.get o || Elab.inServer.get o)

/-- Asks the node for `goal`'s answer, written to `dir` if it has one; `objects` are the goal's
own, which the helper doesn't fetch or write. None if there's an answer now, or else why not, for
the goal's warning. -/
def ask (goal : String) (objects dir : System.FilePath) (mode := "answer") :
    CoreM (Option String) := do
  let o ← getOptions
  let node := cronch.node.get o
  if let some parent := dir.parent then IO.FS.createDirAll parent
  let out ← IO.Process.output {
    cmd := cronch.helper.get o
    args := #[mode, node, goal, objects.toString, dir.toString] }
  if out.exitCode != 0 then
    logWarning m!"cronch: couldn't ask {node}: {out.stderr}"
    return some ""
  if out.stdout.startsWith "answered " then return none
  let reason := out.stdout.trimAscii.toString
  let said := s!"\n{node} answered `{reason}`"
  -- signed/v1, Section 7: the node answers only signed calls, and the helper signs only once the
  -- user has run `cronch login`, or with a key the node doesn't know.
  if reason == "signed/v1:required" then
    return some s!"{said}: it answers only calls from a signed-in user. Run `cronch login` once"
  return some said

/-- The constants of the goal's translation, by the names composition gives them (protocol
`cronch-compose`, `member_suffix`): a definition `<h>`; an opaque, an axiom, or a member of an
inductive `<h>.<its Lean name>` (`<h>.LT`, `<h>.LT.mk`, `<h>.LT.rec`), since translation keeps
those names; a theorem by its construction `<c>.<g>` and, where it is cited, by its goal `<g>`.

Translation keeps no names of definitions, so definitions that differ only by names have one CID:
`outParam` and `semiOutParam` are one definition. Such a CID is left out: it
names no one constant of the file. `placement` decides which of the rest are the file's. -/
def fileNames (summary : Json) : CoreM (Std.HashMap Name Name) := do
  let env ← readEnv
  let some (refs : Std.TreeMap.Raw String Json) := (summary.getObjValD "refs").getObj?.toOption
    | throwError "cronch: the translator's summary has no refs"
  let refs := refs.toList.map fun (n, r) => (n.toName, r)
  -- Every file name of each composed name.
  let mut names : Std.HashMap Name (List Name) := {}
  for (n, r) in refs do
    let keys := match r with
      | .arr #[.str "def", .str h] => match env.find? n with
        | some (.opaqueInfo _) | some (.axiomInfo _) => [Name.mkSimple h ++ n]
        | _ => [Name.mkSimple h]
      | .arr #[.str "member", .str h, _] =>
        match env.find? n with
        | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) => [Name.mkSimple h ++ n]
        | _ => []
      | .arr #[.str "value", .str c, .str g] =>
        if n == `_cronch_goal then [] else [(Name.mkSimple c).str g, Name.mkSimple g]
      | _ => []
    for k in keys do
      names := names.alter k fun ns => some (n :: ns.getD [])
  return names.fold (init := {}) fun m k ns =>
    match ns.eraseDups with | [n] => if env.contains n then m.insert k n else m | _ => m

partial def renameExpr (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (f n) us)
    | .proj s i x => some (.proj (f s) i (renameExpr f x))
    | _ => none

mutual

/-- Whether the file's `a` and `b` are one constant under two names, as far as an answer can tell:
definitions with the same type and value, which translation makes one constant; or theorems with
the same statement, such as `Int.instIsLinearOrder` and `Lean.Grind.instIsLinearOrderInt`, which are
one goal, and which the kernel takes for each other (proof irrelevance). The same up to twins in
turn: `WithBot` and `WithTop` are both `Option`, so `WithBot.some` and `WithTop.some`, whose types
name them, are twins too. Either stands for the other, since the kernel unfolds both to one term. -/
partial def twins (env : Environment) (a b : Name) : Bool :=
  a == b || match env.find? a, env.find? b with
    | some (.defnInfo v), some (.defnInfo w) =>
      v.levelParams.length == w.levelParams.length &&
        sameIn env v.levelParams w.levelParams v.type w.type &&
        sameIn env v.levelParams w.levelParams v.value w.value
    | some (.thmInfo v), some (.thmInfo w) =>
      v.levelParams.length == w.levelParams.length &&
        sameIn env v.levelParams w.levelParams v.type w.type
    | _, _ => false

/-- `sameUpToTwins`, `a`'s universe parameters `us` standing for `b`'s `vs`. -/
partial def sameIn (env : Environment) (us vs : List Name) (a b : Expr) : Bool :=
  sameUpToTwins env (if us == vs then a else a.instantiateLevelParams us (vs.map mkLevelParam)) b

/-- `a == b`, up to binder names, binder kinds and annotations (`@&`), which translation doesn't
keep, where a constant matches its twin (`twins`) and a universe level an equal one (`Type u` is
`Sort (max 1 (u+1))`: export writes levels its own way). -/
partial def sameUpToTwins (env : Environment) (a b : Expr) : Bool :=
  a == b || match a, b with
  | .const x us, .const y vs =>
    us.length == vs.length && (us.zip vs).all (fun (u, v) => u.isEquiv v) && twins env x y
  | .sort u, .sort v => u.isEquiv v
  | .app f a, .app g b => sameUpToTwins env f g && sameUpToTwins env a b
  | .lam _ t a _, .lam _ u b _ | .forallE _ t a _, .forallE _ u b _ =>
    sameUpToTwins env t u && sameUpToTwins env a b
  | .letE _ t v a _, .letE _ u w b _ =>
    sameUpToTwins env t u && sameUpToTwins env v w && sameUpToTwins env a b
  | .proj s i a, .proj r j b => s == r && i == j && sameUpToTwins env a b
  | .mdata _ a, b | a, .mdata _ b => sameUpToTwins env a b
  | _, _ => false

end

/-- The Lean name in `n`, if `n` is `<CID>.<its Lean name>`: how composition names a constant whose
translation keeps its name, which is a member of an inductive, an opaque or an axiom. Lean's kernel
tells `Neg` and `Inv` apart by their names alone, so they are two objects. A theorem's
`<construction>.<goal>` has no Lean name. -/
def leanName (n : Name) : Option Name :=
  match n.components with
  | .str .anonymous h :: k :: _ =>
    if h.startsWith "bafyrei" && !k.toString.startsWith "bafyrei" then
      some (n.replacePrefix (.mkSimple h) .anonymous)
    else none
  | _ => none

/-- The file's name of the answer's constant `n`: given by `names`, learned in `m`, or its own. -/
def knownName (env : Environment) (names m : Std.HashMap Name Name) (n : Name) : Option Name :=
  names[n]? <|> m[n]? <|> (if env.contains n then some n else none) <|>
    (leanName n).filter env.contains

/-- The names `a`, the answer's, says for `b`, the file's, added to `m`, or none if their shapes
differ. -/
partial def matchNames (env : Environment) (exported : LeanExport.ExportedEnv)
    (names m : Std.HashMap Name Name) : Expr → Expr → Option (Std.HashMap Name Name) :=
  go m
where
  known := knownName env names
  go (m : Std.HashMap Name Name) : Expr → Expr → Option (Std.HashMap Name Name)
    | .const x _, .const y _ => match known m x with
      | some f => if twins env f y then some m else none
      -- One that keeps its name, which the file lacks, is none of the file's.
      | none => if env.contains y && exported.constMap.contains x && (leanName x).isNone then
          some (m.insert x y)
        else none
    | .app f a, .app g b => go m f g >>= (go · a b)
    | .lam _ t a _, .lam _ u b _ | .forallE _ t a _, .forallE _ u b _ => go m t u >>= (go · a b)
    | .letE _ t v a _, .letE _ u w b _ => go m t u >>= (go · v w) >>= (go · a b)
    | .proj s i a, .proj r j b =>
      if i != j then none else
      let m := match known m s with | some _ => m | none => m.insert s r
      if (known m s) != some r then none else go m a b
    | .mdata _ a, b | a, .mdata _ b => go m a b
    | a, b => if a == b || (a.isSort && b.isSort) then some m else none

/-- The file's names of the answer's constants that `names` can't give, learned from how the
constants it can give use them: translation keeps no names of definitions, so their names come from
the file's type of a constant they appear in. `Nat.add_assoc`'s type, read beside the answer's, says
which definition is `HAdd.hAdd`, and so on. The first name learned for a constant is kept: of two
that share a CID, such as `WithBot` and `WithTop`, either will do (`twins`).
A wrong one makes the kernel reject the answer, never accept a wrong one. -/
partial def learnNames (exported : LeanExport.ExportedEnv) (names : Std.HashMap Name Name) :
    CoreM (Std.HashMap Name Name) := do
  let env ← readEnv
  let known := knownName env names
  let go := matchNames env exported names
  -- Each constant whose file name is known, its type read beside the file's.
  let mut m : Std.HashMap Name Name := {}
  let mut todo := exported.constOrder.toList.filterMap fun n => (known {} n).map (n, ·)
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let (x, y) := todo.head!
    todo := todo.tail!
    if seen.contains x then continue
    seen := seen.insert x
    let (some a, some b) := (exported.constMap[x]?, env.find? y) | continue
    let some m' := go m a.type b.type | continue
    -- What only a definition's value uses is learned there.
    let m' := match a, b with
      | .defnInfo v, .defnInfo w => (go m' v.value w.value).getD m'
      | _, _ => m'
    -- An inductive's constructors, by their order.
    let ctors := match a, b with
      | .inductInfo v, .inductInfo w =>
        if v.ctors.length == w.ctors.length then v.ctors.zip w.ctors else []
      | _, _ => []
    let fresh := (m'.toList.filter fun (k, _) => !m.contains k) ++
      (ctors.filter fun (k, _) => (known m' k).isNone)
    m := fresh.foldl (fun m (k, v) => m.insert k v) m'
    todo := fresh ++ todo
  return m

/-- Where each constant of `exported` goes: at the file's constant `names` gives it, or its own
name if the file has one of that name (a built-in), where that constant has the same type (and
constructors' types) once renamed; otherwise under `under`, to be added and checked. A constant
used where the file's is skipped needs no check: everything that uses it is checked against the
file's. Same names and another type make another constant: it goes under `under`, and so does
anything whose type names it. A constructor or recursor goes where its inductive goes. -/
def placement (exported : LeanExport.ExportedEnv) (names : Std.HashMap Name Name)
    (under : Name) : CoreM (Name → Name) := do
  let env ← readEnv
  -- The answer is added to the file, so it can use only what the file sees.
  let own ← getEnv
  let owner (n : Name) : Name := match exported.constMap[n]? with
    | some (.ctorInfo v) => v.induct
    | some (.recInfo v) => v.all.headD n
    | _ => n
  let file (n : Name) : Option Name :=
    match (knownName env names {} n).filter own.contains with
    | some m => some m
    | none => match exported.constMap[n]? with
      -- A recursor is named after its inductive, whose name may be learned and not given.
      | some (.recInfo _) => names[owner n]?.map (n.updatePrefix ·)
      | _ => none
  let place (kept : NameSet) (n : Name) : Name :=
    if kept.contains (owner n) then (file n).getD (under ++ n) else under ++ n
  let mut kept : NameSet := {}
  for n in exported.constOrder do
    let some c := exported.constMap[n]? | continue
    if c matches .ctorInfo _ | .recInfo _ then continue
    let members := match c with | .inductInfo v => v.all | _ => [n]
    let tried := members.foldl (·.insert ·) kept
    let same (m : Name) : Bool := match exported.constMap[m]?, (file m).bind env.find? with
      | some a, some b => a.levelParams.length == b.levelParams.length &&
          sameUpToTwins env ((renameExpr (place tried) a.type).instantiateLevelParams a.levelParams
            (b.levelParams.map mkLevelParam)) b.type
      | _, _ => false
    let ctors (m : Name) : List Name := match exported.constMap[m]? with
      | some (.inductInfo v) => v.ctors | _ => []
    if members.all fun m => same m && (ctors m).all same then kept := tried
  return place kept

/-- The constants of `exported` that `thm` needs added, each placed by `f`: what it reaches, not
entering a constant the file has. What only the file's own definitions use is none of them. -/
def needed (exported : LeanExport.ExportedEnv) (f : Name → Name) (thm : Name) :
    CoreM NameSet := do
  let env ← getEnv
  let mut need : NameSet := {}
  let mut todo := [thm]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if need.contains n || env.contains (f n) then continue
    let some c := exported.constMap[n]? | continue
    need := need.insert n
    let group := match c with
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | .inductInfo v => v.all
      | _ => []
    todo := c.getUsedConstantsAsSet.toList ++ group ++ todo
  return need

/-- Adds the declarations `need` of `exported` to the environment, each named by `f`, in their
order, skipping those the environment has. The kernel checks each; an axiom the environment lacks is
refused, so an answer can prove nothing by assuming it. Constructors and recursors are the
kernel's own, made with their inductive. -/
def addExported (exported : LeanExport.ExportedEnv) (need : NameSet) (f : Name → Name) :
    CoreM Unit := do
  let ty (c : ConstantInfo) := renameExpr f c.type
  let under := (← getEnv).asyncPrefix?.getD .anonymous ++ `cronch
  for n in exported.constOrder do
    if !need.contains n || (← getEnv).contains (f n) then continue
    let some c := exported.constMap[n]? | continue
    match c with
    | .defnInfo v =>
      let d : Declaration := .defnDecl { v with
        name := f n, type := ty c, value := renameExpr f v.value, all := v.all.map f }
      addDecl d
      unless ← Meta.MetaM.run' (Meta.isProp (ty c)) do
        Meta.MetaM.run' (compileProgram under d)
    | .thmInfo v =>
      if ← Meta.MetaM.run' (Meta.isProp (ty c)) then
        addDecl <| .thmDecl { v with name := f n, type := ty c, value := renameExpr f v.value, all := v.all.map f }
      else
        let d : Declaration := .defnDecl {
          name := f n, levelParams := v.levelParams, type := ty c, value := renameExpr f v.value,
          hints := .abbrev, safety := .safe, all := v.all.map f }
        addDecl d
        Meta.MetaM.run' (compileProgram under d)
    | .opaqueInfo v => addDecl <| .opaqueDecl { v with
        name := f n, type := ty c, value := renameExpr f v.value, all := v.all.map f }
    | .inductInfo v =>
      let types ← v.all.mapM fun t => do
        let some (ConstantInfo.inductInfo w) := exported.constMap[t]?
          | throwError "cronch: the answer's export lacks {t}"
        let ctors ← w.ctors.mapM fun k => do
          let some k' := exported.constMap[k]? | throwError "cronch: the answer's export lacks {k}"
          pure { name := f k, type := ty k' : Constructor }
        -- from Lean 4.38 `w` also says what a kernel worked out about it, and this one checks that
        pure ({ w with name := f t, type := renameExpr f w.type, ctors } : InductiveType)
      addDecl <| .inductDecl v.levelParams v.numParams types v.isUnsafe
    | .ctorInfo _ | .recInfo _ => pure ()
    | .axiomInfo _ | .quotInfo _ =>
      throwError "cronch: the answer rests on {f n}, an axiom this file doesn't have"

/-- The file's name for the import's constant `n`: its own, or if the file can't see it, as a
`module` file can't see the lemmas `simp` makes in Mathlib's private parts, that of a copy added
under `under`, with copies of what it uses. The kernel checks each. -/
partial def copyHidden (from' : Environment) (under n : Name) : CoreM Name := do
  if (← getEnv).contains n then return n
  let copy := under.str n.toString
  if (← getEnv).contains copy then return copy
  let some c := from'.find? n | throwError "cronch: the answer uses {n}, which this file's imports lack"
  let mut names : Std.HashMap Name Name := {}
  for u in c.getUsedConstantsAsSet do
    unless (← getEnv).contains u do names := names.insert u (← copyHidden from' under u)
  let rename := renameExpr fun u => names.getD u u
  match c with
  | .thmInfo v => addDecl <| .thmDecl { v with
      name := copy, type := rename v.type, value := rename v.value, all := [copy] }
  | .defnInfo v => addDecl <| .defnDecl { v with
      name := copy, type := rename v.type, value := rename v.value, all := [copy] }
  | _ => throwError "cronch: the answer uses {n}, which this file can't see"
  return copy

/-- `n` as JSON, one string or number for each of its components. `String.toName` doesn't read back
what `Name.toString` writes for a name with macro scopes, as some of Mathlib's theorems have. -/
def nameJson (n : Name) : String :=
  let part : Name → Json
    | .str _ s => .str s
    | .num _ k => toJson k
    | .anonymous => .null
  (Json.arr (n.components.toArray.map part)).compress

/-- The name `nameJson` wrote as `s`, or `s` itself as a name, as `dir/local` had it up to 0.9.5. -/
def readName (s : String) : Name := match Json.parse s with
  | .ok (.arr parts) => parts.foldl (init := .anonymous) fun n p => match p with
    | .str s => .str n s
    | p => .num n (p.getNat?.toOption.getD 0)
  | _ => s.toName

/-- Checks the answer in `dir` to the goal whose translation is `summary` and `objects`, and adds
it to the environment: each `(construction, goal)` of `dir/pairs` composed by `cronch-compose`
into Lean declarations, renamed to the file's own constants where the translation names them,
the others placed under `cronch` (and the declaration being elaborated), and added for the kernel
to check. What `dir/from-file` names is translated from the file, as the goal is, and its objects
and names are the answer's too. A cited goal is the theorem of its own pair, which comes before,
or the file's own theorem when the file has the one the pair was made from. The constant that proves the goal, and
the construction's CID. -/
def addAnswer (dir objects : System.FilePath) (summary : Json) : CoreM (Name × String) := do
  let compose := cronch.compose.get (← getOptions)
  let language := (summary.getObjValD "language").getStr?.toOption.getD ""
  -- A proof found here names the file's constants its translation has, which the goal's may not.
  let refs := dir / "refs"
  let summary ← if ← refs.pathExists then
      pure <| Json.mkObj [("refs", ← IO.ofExcept (Json.parse (← IO.FS.readFile refs)))]
    else pure summary
  -- What a kept answer leaves to the file (`saveAnswer`): translated from it, as the goal is, with
  -- the names of what that makes, which the answer's own come before.
  IO.FS.withTempDir fun fromFile => do
  let stated ← do
    let list := dir / "from-file"
    if ← list.pathExists then
      pure <| (← IO.FS.readFile list).splitOn "\n" |>.filter (· ≠ "") |>.map readName
    else pure []
  let fileRefs : List (Name × Json) ← if stated.isEmpty then pure [] else do
    let lines ← Meta.MetaM.run' (exportFromFile stated)
    Meta.MetaM.run' <| withTranslation lines fun summary made => do
      for e in ← made.readDir do
        IO.FS.writeBinFile (fromFile / e.fileName) (← IO.FS.readBinFile e.path)
      return match (summary.getObjValD "refs").getObj? with
        | .ok (m : Std.TreeMap.Raw String Json) =>
          m.toList.map fun (n, r) => (fromFileName n.toName, r)
        | .error _ => []
  let summary := match (summary.getObjValD "refs").getObj? with
    | .ok (m : Std.TreeMap.Raw String Json) =>
      let own := m.toList.map fun (n, r) => (n.toName, r)
      let ownNames : NameSet := own.foldl (·.insert ·.1) {}
      Json.mkObj [("refs", Json.mkObj <| (own ++ fileRefs.filter (!ownNames.contains ·.1)).map
        fun (n, r) => (n.toString, r))]
    | .error _ => summary
  let mut names ← fileNames summary
  -- The file's theorem for each goal its translation states, where several make one goal too.
  for (n, r) in fileRefs do
    if let .arr #[.str "value", _, .str g] := r then
      if (← getEnv).contains n && !names.contains (Name.mkSimple g) then
        names := names.insert (Name.mkSimple g) n
  let pairs := (← IO.FS.readFile (dir / "pairs")).splitOn "\n" |>.filter (· ≠ "")
  if pairs.isEmpty then throwError "cronch: {dir}/pairs is empty"
  -- A cited goal the file already proves, by a theorem the translation made the pair from, is not
  -- composed: the last pair cites it by its goal, which `placement` puts at that theorem once
  -- their types match. Several of the file's theorems can make one pair (`instInhabitedRat._proof_1`
  -- and a private `_proof_1_2` with the same statement and proof); any of them will do. Only the
  -- last pair, the answer itself, is always composed.
  let env ← getEnv
  let mut proves : Std.HashMap (String × String) Name := {}
  if let .ok (refs : Std.TreeMap.Raw String Json) := (summary.getObjValD "refs").getObj? then
    for (n, r) in refs.toList do
      if let .arr #[.str "value", .str c, .str g] := r then
        if env.contains n.toName && !proves.contains (c, g) then
          proves := proves.insert (c, g) n.toName
  let mut composed : Array (String × String) := #[]
  for pair in pairs.dropLast do
    let [c, g] := pair.splitOn " " | throwError "cronch: {dir}/pairs: {pair}"
    match proves[(c, g)]? with
    | some n => names := names.insert (Name.mkSimple g) n
    | none => composed := composed.push (c, g)
  -- Inside a declaration, Lean adds only constants under its name.
  let under := env.asyncPrefix?.getD .anonymous ++ `cronch
  -- The file's theorems `Cronch/Local.lean` found for goals the answer cites.
  let found := dir / "local"
  if ← found.pathExists then
    for line in (← IO.FS.readFile found).splitOn "\n" do
      if let g :: n@(_ :: _) := line.splitOn " " then
        let n := readName (" ".intercalate n)
        -- `foo.eq_1` is made when it is first asked for.
        if isReservedName env n then executeReservedNameAction n
        let n ← if (← getEnv).contains n then pure n else
          withOptions (Elab.async.set · false) (copyHidden (← readEnv) under n)
        names := names.insert (Name.mkSimple g) n
  let [c, g] := pairs.getLast!.splitOn " " | throwError "cronch: {dir}/pairs: {pairs.getLast!}"
  composed := composed.push (c, g)
  let skipped := names
  IO.FS.withTempDir fun tmp => do
    let mut names := skipped
    let all := tmp / "objects"
    IO.FS.createDirAll all
    for d in [fromFile, objects, dir] do
      for e in ← d.readDir do
        if !["pairs", "refs", "local", "from-file"].contains e.fileName then
          IO.FS.writeBinFile (all / e.fileName) (← IO.FS.readBinFile e.path)
    IO.FS.writeFile (tmp / "pairs") <|
      String.join (composed.toList.map fun (c, g) => s!"{c} {g}\n")
    let out ← IO.Process.output {
      cmd := compose
      args := #[Lean.versionString, Lean.githash, language, all.toString,
        (tmp / "pairs").toString, (tmp / "formed").toString, ← exportFormat] }
    if out.exitCode != 0 then
      throwError "cronch: {compose} failed: {out.stderr}"
    let lines := out.stdout.splitOn "\n" |>.filter (· ≠ "")
    if lines.length != composed.size then
      throwError "cronch: {compose} answered {lines.length} of {composed.size} pairs in {dir}"
    let mut last := (Name.anonymous, "")
    for (line, (c, g)) in lines.zip composed.toList do
      let pair := s!"{c} {g}"
      let answer ← IO.ofExcept (Json.parse line)
      let formed ← match answer.getObjValAs? String "formed" with
        | .ok formed => pure formed
        | .error _ => throwError "cronch: {dir}: composing {pair} refused: \
            {answer.getObjValD "refused"}"
      let exported ← IO.FS.withFile (tmp / "formed" / formed) .read fun h =>
        LeanExport.parseStream (.ofHandle h)
      let thm := (Name.mkSimple c).str g
      -- Names learned from one pair hold for the next: the answer's names are its objects'.
      names := (← learnNames exported names).fold (·.insert) names
      let mut place ← placement exported names under
      let mut need ← needed exported place thm
      -- The file's names for the lemmas it needs can be ones the file can't see.
      let hidden := need.toList.filterMap fun n => match exported.constMap[n]? with
        | some (.axiomInfo _) => names[n]?.map (n, ·)
        | _ => none
      unless hidden.isEmpty do
        for (n, m) in hidden do
          names := names.insert n (← withOptions (Elab.async.set · false) (copyHidden (← readEnv) under m))
        place ← placement exported names under
        need ← needed exported place thm
      -- Checked now, so that nothing is said to be checked before the kernel has.
      withOptions (Elab.async.set · false) (addExported exported need place)
      names := names.insert (Name.mkSimple g) (place thm)
      last := (place thm, c)
    return last

end Cronch
