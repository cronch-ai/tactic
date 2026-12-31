import Cronch

-- A tool by wishing: a goal whose type is data, a program with its spec. Here the answer is kept
-- by hand, the way a search's answer would be: `keep_answer t` closes the goal with the term `t`
-- and keeps it in `cronch.answers`, with the tactic's own `Cronch.saveAnswer`.
open Lean Elab Tactic Meta in
elab "keep_answer " t:term : tactic => do
  let (g, spec) ← Cronch.closedGoal (← getMainGoal)
  let us := Cronch.specLevelParams spec (← Term.getLevelNames).reverse
  let value ← Term.withoutErrToSorry <| withLCtx {} {} do
    let v ← Term.elabTermEnsuringType t spec
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  let answers := System.FilePath.mk (Cronch.cronch.answers.get (← getOptions))
  Cronch.withGoal spec us fun cid _ objects => do
    let c ← Cronch.saveAnswer spec us value cid objects (answers / cid)
    logInfo m!"keep_answer: kept {c} for {cid}"
  g.assign value
  replaceMainGoal []

def isqrt : { f : Nat → Nat // ∀ n, f n * f n ≤ n ∧ n < (f n + 1) * (f n + 1) } :=
  by keep_answer ⟨Nat.sqrt, fun n => ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩⟩
