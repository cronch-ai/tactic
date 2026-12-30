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

/-- Whether `cronch.translate` names a file, by path or by name on `PATH`. -/
def translatorFound : CoreM Bool := do
  let cmd := cronch.translate.get (← getOptions)
  if cmd.contains '/' then return ← System.FilePath.pathExists cmd
  let path := (← IO.getEnv "PATH").getD ""
  path.splitOn ":" |>.anyM fun d => (System.FilePath.mk d / cmd).pathExists

/-- The built-ins (protocol `spec/languages/lean4.md`, "The Built-in Table"). The translator makes the
language from them when the export declares them all. -/
def builtins : List Name := [
  ``Nat, ``Nat.zero, ``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
  ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
  ``Nat.shiftRight, ``String, ``String.ofList, ``Char, ``Char.ofNat, ``List, ``List.nil,
  ``List.cons, ``Bool, ``Bool.true, ``eagerReduce, ``Eq, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind,
  ``outParam, ``semiOutParam, ``optParam, ``autoParam, ``propext, ``Quot.sound, ``Classical.choice,
  ``Not, ``Ne, ``GT.gt, ``LT.lt, ``GE.ge, ``LE.le, ``False]

/-- The goal `mvar` with every hypothesis reverted into it, as `revert` does: a goal with no local
variables, whose type `spec` states the whole local context, `∀ x, ∀ (h : P x), T`. A `let` stays a
`let`, with its value. Keeping only the variables `T` uses would drop a hypothesis such as `h`,
and could make a true goal false. `mvar` is assigned in terms of the new goal, so closing that
closes `mvar`. Fails on a goal that still has metavariables. -/
def closedGoal (mvar : MVarId) : MetaM (MVarId × Expr) := do
  let fvars ← mvar.withContext do
    let t ← instantiateMVars (← mvar.getType)
    if t.hasMVar then
      throwError "cronch: the goal still has metavariables (or universes not yet named); \
        state them, for example with `.\{u}`, so the goal is fixed:{indentExpr t}"
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g) ← mvar.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  let spec ← instantiateMVars (← g.getType)
  if spec.hasMVar || spec.hasFVar then
    throwError "cronch: a hypothesis still has metavariables, or can't be reverted:{indentExpr spec}"
  return (g, spec)

/-- The universe parameters `spec` uses, in the order the declaration being elaborated declares
them (user names first, in their order, then the rest sorted, as Lean orders them). -/
def specLevelParams (spec : Expr) (declared : List Name) : List Name :=
  let used := (collectLevelParams {} spec).params
  let first := declared.filter used.contains
  first ++ ((used.filter (!first.contains ·)).qsort Name.lt).toList

/-- The `lean4export` lines of a theorem named `aux` of type `spec` whose value is `value`, or
`sorry`, with the built-ins and every constant they use. -/
def exportSpec (spec : Expr) (us : List Name) (aux : Name) (value : Option Expr := none) :
    MetaM String := do
  let value ← match value with | some v => pure v | none => mkSorry spec false
  withoutModifyingEnv do
    -- Not the file's own `sorry`, so not warned of.
    withOptions (warn.sorry.set · false) do
      addDecl <| .thmDecl { name := aux, levelParams := us, type := spec, value }
    let env ← getEnv
    -- Exporting all a Mathlib goal uses allocates a lot, which Lean counts as heartbeats; it isn't
    -- elaboration, so they are given back, or the next step of `cronch` runs out.
    let heartbeats ← IO.getNumHeartbeats
    let (out, _) ← IO.FS.withIsolatedStreams (LeanExport.dumpEnv env (builtins ++ [aux]))
    IO.setNumHeartbeats heartbeats
    return out

/-- What translating the `lean4export` lines `lines` makes, which `k` is given: the translator's
summary, and the directory of the objects it wrote, which lasts until `k` returns. -/
def withTranslation [Monad m] [MonadFinally m] [MonadLiftT IO m] [MonadLiftT MetaM m]
    (lines : String) (k : (summary : Json) → (objects : System.FilePath) → m α) : m α := do
  IO.FS.withTempDir fun dir => do
    let objects := dir / "objects"
    let summary ← liftM (m := MetaM) do
      let translate := cronch.translate.get (← getOptions)
      let file := dir / "goal.ndjson"
      IO.FS.writeFile file lines
      let out ← IO.Process.output {
        cmd := translate, args := #[file.toString, objects.toString] }
      if out.exitCode != 0 then
        throwError "cronch: {translate} failed: {out.stderr}"
      IO.ofExcept (Json.parse out.stdout)
    k summary objects

/-- What translating `spec` makes, which `k` is given: the goal's CID, the translator's summary,
and the directory of the objects it wrote, which lasts until `k` returns. A theorem whose value is
`sorry` alone has one goal, its own, which is also its hole. -/
def withGoal [Monad m] [MonadFinally m] [MonadLiftT IO m] [MonadLiftT MetaM m]
    (spec : Expr) (us : List Name)
    (k : (goal : String) → (summary : Json) → (objects : System.FilePath) → m α) : m α := do
  let aux := `_cronch_goal
  withTranslation (← liftM (exportSpec spec us aux)) fun summary objects => do
    match summary.getObjValD "refs" |>.getObjValD aux.toString with
    | .arr #[.str "value", _, .str g] => k g summary objects
    | r => liftM (m := MetaM) <|
      throwError "cronch: no goal for the statement in the translator's summary: {r}"

end Cronch
