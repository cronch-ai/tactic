/-
`by cronch`: in place of `sorry`, makes the Cronch goal at this point, prints its CID and its
page, and leaves the goal open as `sorry` does. Build step 1 of platform
`docs/2026-12-23-by-cronch.md`: nothing leaves the machine.
-/
import Cronch.Goal

open Lean Elab Tactic Meta

namespace Cronch

/-- The page of a goal. -/
def goalPage (cid : String) : String := s!"https://cronch.org/goals/{cid}"

/-- `cronch` closes the goal as `sorry` does, after making its Cronch goal and naming it in a
warning with a link to its page. -/
syntax (name := cronch) "cronch" : tactic

@[tactic cronch] def evalCronch : Tactic := fun _ => do
  let goal ← getMainGoal
  unless ← isProp (← goal.getType) do
    throwError "cronch: the goal is not a proposition"
  let spec ← closedSpec goal
  let us := specLevelParams spec (← Term.getLevelNames).reverse
  let cid ← goalCid spec us
  logWarning m!"cronch: open goal {cid}\n{goalPage cid}"
  goal.admit
  replaceMainGoal []

end Cronch
