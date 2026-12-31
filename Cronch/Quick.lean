/-
Quick tactics, on this machine: `grind`, `simp`, `omega`, `decide` and `rfl`, tried on the goal under a
small heartbeat limit, in the file's own environment (its instances and attributes, which kernel
form keeps none of); then `grind` and `simp` again, unfolding the file's own definitions the goal
uses and any constants `cronch [...]` names. A proof one finds is kept as an answer, like a
node's.
-/
module

public meta import Lean
public meta import LeanExport.Parse
public import Cronch.Goal

public meta section

open Lean Elab Tactic Meta

namespace Cronch

register_option cronch.quick : Bool := {
  defValue := true
  descr := "Whether `cronch` tries quick tactics on a goal it has no answer for"
}

register_option cronch.name : Bool := {
  defValue := true
  descr := "Whether `cronch` names every goal: an open goal's CID and page, and a quick tactic's \
    proof kept as the goal's answer. Off, it names a goal only to look it up (in the editor, with \
    `cronch.pull`, or in `cronch.answers`) and uses a quick tactic's proof as found"
}

register_option cronch.heartbeats : Nat := {
  defValue := 20000
  descr := "The heartbeats (in thousands, as `maxHeartbeats`) each quick tactic may use"
}

/-- The definitions of this file that `e` uses, and those they use in turn, in the order they are
found. Imported definitions have the library's own simp lemmas; this file's have none. -/
def fileDefs (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut defs := #[]
  let mut todo := e.getUsedConstants.toList
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some (.defnInfo d) := env.find? c | continue
    if (env.getModuleIdxFor? c).isSome || c.isInternal || isInstanceCore env c ||
        (env.getProjectionFnInfo? c).isSome || isMatcherCore env c then continue
    defs := defs.push c
    todo := d.value.getUsedConstants.toList ++ todo
  return defs

/-- The quick tactics, in the order they are tried: each alone, then, if there is anything to
unfold (`unfold`, by name), `grind` and `simp` with it. `rfl` closes what is true by definition
through an instance of the file, such as `x ∈ s`, which the others don't unfold. `simp` also states a function equation
point by point (`funext_iff`) and a statement about every `i : Fin (n + 1)` for `0` and each
successor (`Fin.forall_fin_succ`), so `f = g` on `Fin 3` becomes three equations; `grind` gets
what `simp` leaves. -/
def quickTactics (unfold : Array Name) : MetaM (List (TSyntax `tactic)) := do
  let alone := [← `(tactic| grind), ← `(tactic| simp), ← `(tactic| omega), ← `(tactic| decide),
    ← `(tactic| rfl)]
  if unfold.isEmpty then return alone
  let ids ← unfold.mapM fun n => return mkIdent (← unresolveNameGlobal n)
  let grindArgs : Array (TSyntax `Lean.Parser.Tactic.grindParam) ←
    ids.mapM fun i => `(Lean.Parser.Tactic.grindParam| $i:ident)
  let simpArgs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ←
    (ids ++ #[mkIdent ``funext_iff, mkIdent ``Fin.forall_fin_succ]).mapM fun i =>
      `(Lean.Parser.Tactic.simpLemma| $i:ident)
  return alone ++
    [← `(tactic| grind [$grindArgs,*]), ← `(tactic| (simp [$simpArgs,*] <;> grind))]

/-- `tac` on one line, however long, so that it can be copied out of the message whole. -/
def oneLine (tac : TSyntax `tactic) : MetaM String :=
  return (← PrettyPrinter.ppTactic tac).pretty 100000

/-- A proof of `spec` by the first quick tactic that closes it, and that tactic. `spec` is the
closed goal, so the tactics see no local variable, only what the goal states: a proof that used
a hypothesis the goal doesn't close over would not prove the goal. Nothing a failed tactic does
is kept. -/
def quickProof (spec : Expr) (hints : Array Name := #[]) :
    TacticM (Option (Expr × TSyntax `tactic)) := do
  let limit := cronch.heartbeats.get (← getOptions) * 1000
  let defs ← fileDefs spec
  for tac in ← quickTactics (defs ++ hints.filter (!defs.contains ·)) do
    let s ← saveState
    let found ← tryCatchRuntimeEx
      (withTheReader Core.Context ({ · with maxHeartbeats := limit }) <| withCurrHeartbeats <|
        Term.withoutErrToSorry <| withLCtx {} {} do
          let m ← mkFreshExprMVar spec .syntheticOpaque
          let rest ← Tactic.run m.mvarId! (evalTactic (← `(tactic| (intros; $tac:tactic))))
          let proof ← instantiateMVars m
          if rest.isEmpty && !proof.hasMVar && !proof.hasSorry then return some proof
          return none)
      fun _ => pure none
    if let some proof := found then return some (proof, tac)
    s.restore
  return none

/-- Writes `proof`, a proof of `spec` whose goal is `goal`, to `dir` as an answer: `pairs`, one
`<construction> <goal>` line per theorem its translation cites, each after the theorems it uses
and `goal`'s last; `refs`, the translator's names for the constants the answer's objects link, by
which they are named back (`fileNames`); and every object the construction reaches that `objects`
(the goal's own) lacks. A cited theorem the file can use is not followed into its proof: `addAnswer`
takes the file's own for it, so its proof would be written and never read. Only its pair is kept,
by which `addAnswer` finds the file's theorem. The construction that proves `goal`. -/
def saveAnswer (spec : Expr) (us : List Name) (proof : Expr) (goal : String)
    (objects dir : System.FilePath) : MetaM String := do
  let aux := `_cronch_goal
  let lines ← exportSpec spec us aux proof
  withTranslation lines fun summary out => do
    let refs := summary.getObjValD "refs"
    let pair (n : Name) : Option (String × String) := match refs.getObjValD n.toString with
      | .arr #[.str "value", .str c, .str g] => some (c, g)
      | _ => none
    let some (construction, g) := pair aux
      | throwError "cronch: no construction for the proof in the translator's summary"
    unless g == goal do
      throwError "cronch: the proof's statement translates to {g}, not the goal {goal}"
    let exported ← LeanExport.parseStream (.ofBuffer (← IO.mkRef { data := lines.toUTF8 }))
    -- Each goal's construction: the first theorem's that has it as its statement.
    let mut answers : Std.HashMap String String := {}
    for n in exported.constOrder do
      if let some (c, g) := pair n then
        if n != aux && !answers.contains g then answers := answers.insert g c
    -- The pairs of theorems this file can use, by the same test as `addAnswer`'s: in a `module`
    -- file, an import's private theorem is exported but not usable, so its proof is kept. Nor is a
    -- theorem the proof itself added under the declaration (`fin_ite._proof_1_2`, private in a
    -- `module` file), or one that Lean made in this file when a proof asked for it (`foo.eq_1`, by
    -- `rw [foo]`): the next build won't have it.
    let env ← getEnv
    let own := env.asyncPrefix?.getD .anonymous
    let mut usable : Std.HashSet (String × String) := {}
    for n in exported.constOrder do
      if let some cg := pair n then
        let onDemand := isReservedName env n && (env.getModuleIdxFor? n).isNone
        if n != aux && env.contains n && !onDemand &&
            (own.isAnonymous || !own.isPrefixOf (privateToUserName n)) then
          usable := usable.insert cg
    -- Only the theorems the construction reaches are cited: the others' answers would be checked
    -- for nothing. A usable one's proof is not followed.
    let links (o : String) : List String := match summary.getObjValD "objects" |>.getObjValD o with
      | .arr ls => ls.toList.filterMap (·.getStr?.toOption)
      | _ => []
    let mut reached : Std.HashSet String := {}
    let mut todo := [construction]
    while !todo.isEmpty do
      let o := todo.head!
      todo := todo.tail!
      unless reached.contains o do
        reached := reached.insert o
        let proof := answers[o]?.toList.filter fun c => c != construction && !usable.contains (c, o)
        todo := links o ++ proof ++ todo
    let mut pairs : Array (String × String) := #[]
    for n in exported.constOrder do
      if let some (c, g) := pair n then
        if n != aux && answers[g]? == some c &&
            (reached.contains c || (usable.contains (c, g) && reached.contains g)) then
          pairs := pairs.push (c, g)
    pairs := pairs.push (construction, goal)
    IO.FS.createDirAll dir
    for e in ← out.readDir do
      if reached.contains e.fileName && !(← (objects / e.fileName).pathExists) then
        IO.FS.writeBinFile (dir / e.fileName) (← IO.FS.readBinFile e.path)
    -- Only the names of objects the answer reaches: the rest name nothing it has.
    let named : Json → Bool
      | .arr xs => xs.any fun x => (x.getStr?.toOption.map reached.contains).getD false
      | _ => false
    let refs := match refs.getObj? with
      | .ok (m : Std.TreeMap.Raw String Json) =>
        Json.mkObj (m.toList.filter fun (_, r) => named r)
      | .error _ => refs
    IO.FS.writeFile (dir / "refs") refs.compress
    IO.FS.writeFile (dir / "pairs") <| String.join (pairs.toList.map fun (c, g) => s!"{c} {g}\n")
    return construction

end Cronch
