/-
The Cronch goal at a point of a proof: the goal that translating the same file with `sorry` at
that point would make (protocol `spec/languages/lean4.md`, "Translation", the rule for
`sorryAx`), and its CID.
-/
import Lean
import LeanExport

open Lean Meta

namespace Cronch

register_option cronch.translate : String := {
  defValue := "cronch-lean4-translate"
  descr := "The protocol's `cronch-lean4-translate` binary, by path or by name on PATH"
}

/-- The built-ins (protocol `spec/languages/lean4.md`, "The Built-in Table"). The translator makes the
language from them when the export declares them all. -/
def builtins : List Name := [
  ``Nat, ``Nat.zero, ``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
  ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
  ``Nat.shiftRight, ``String, ``String.ofList, ``Char, ``Char.ofNat, ``List, ``List.nil,
  ``List.cons, ``Bool, ``Bool.true, ``eagerReduce, ``Eq, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind,
  ``outParam, ``semiOutParam, ``optParam, ``autoParam, ``propext, ``Quot.sound, ``Classical.choice,
  ``Not, ``Ne, ``GT.gt, ``LT.lt, ``GE.ge, ``LE.le, ``False]

/-- `∀ xs, T` for the goal `mvar`, where `xs` are the local variables `T` uses, with the ones
their types use, in context order: the binders the translator closes a hole over. A `let` variable is closed over by its type,
as the translator does. Fails on a goal that still has metavariables. Also gives `xs`, so that
`spec` applied to them is the goal again. -/
def closedSpec (mvar : MVarId) : MetaM (Array Expr × Expr) := mvar.withContext do
  let t ← instantiateMVars (← mvar.getType)
  if t.hasMVar then
    throwError "cronch: the goal still has metavariables (or universes not yet named); \
      state them, for example with `.\{u}`, so the goal is fixed:{indentExpr t}"
  let lctx ← getLCtx
  let decls := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d
  let mut used : FVarIdSet := (collectFVars {} t).fvarSet
  -- Close over the binders' types, innermost first, so each type's variables are seen.
  for d in decls.reverse do
    if used.contains d.fvarId then
      let ty ← instantiateMVars d.type
      for f in (collectFVars {} ty).fvarIds do
        used := used.insert f
  let xs := decls.filter (used.contains ·.fvarId)
  let fvars := xs.map (mkFVar ·.fvarId)
  let mut spec := t.abstract fvars
  for i in (List.range xs.size).reverse do
    let d := xs[i]!
    let ty := (← instantiateMVars d.type).abstract (fvars.extract 0 i)
    spec := .forallE d.userName ty spec d.binderInfo
  return (fvars, spec)

/-- The universe parameters `spec` uses, in the order the declaration being elaborated declares
them (user names first, in their order, then the rest sorted, as Lean orders them). -/
def specLevelParams (spec : Expr) (declared : List Name) : List Name :=
  let used := (collectLevelParams {} spec).params
  let first := declared.filter used.contains
  first ++ ((used.filter (!first.contains ·)).qsort Name.lt).toList

/-- The `lean4export` lines of `spec` as the type of a theorem named `aux` whose value is
`sorry`, with the built-ins and every constant `spec` uses. -/
def exportSpec (spec : Expr) (us : List Name) (aux : Name) : MetaM String := do
  let value ← mkSorry spec false
  withoutModifyingEnv do
    -- Not the file's own `sorry`, so not warned of.
    withOptions (warn.sorry.set · false) do
      addDecl <| .thmDecl { name := aux, levelParams := us, type := spec, value }
    let env ← getEnv
    let (out, _) ← IO.FS.withIsolatedStreams (LeanExport.dumpEnv env (builtins ++ [aux]))
    return out

/-- What translating `spec` makes, which `k` is given: the goal's CID, the translator's summary,
and the directory of the objects it wrote, which lasts until `k` returns. A theorem whose value is
`sorry` alone has one goal, its own, which is also its hole. -/
def withGoal (spec : Expr) (us : List Name)
    (k : (goal : String) → (summary : Json) → (objects : System.FilePath) → MetaM α) : MetaM α := do
  let aux := `_cronch_goal
  let lines ← exportSpec spec us aux
  let translate := cronch.translate.get (← getOptions)
  IO.FS.withTempDir fun dir => do
    let file := dir / "goal.ndjson"
    IO.FS.writeFile file lines
    let objects := dir / "objects"
    let out ← IO.Process.output {
      cmd := translate, args := #[file.toString, objects.toString] }
    if out.exitCode != 0 then
      throwError "cronch: {translate} failed: {out.stderr}"
    let summary ← IO.ofExcept (Json.parse out.stdout)
    match summary.getObjValD "refs" |>.getObjValD aux.toString with
    | .arr #[.str "value", _, .str g] => k g summary objects
    | r => throwError "cronch: no goal for the statement in the translator's summary: {r}"

end Cronch
