/-
`by cronch`: in place of `sorry`, makes the Cronch goal at this point and closes it with its answer
if there is one, or with a proof a quick tactic finds, checked by Lean's kernel; otherwise prints
its CID and page, and leaves the goal open as `sorry` does. With a request, `cronch bounty 10 post`
or `cronch task 1 600 post`, an open goal is put to others (`Cronch.Request`). Build steps 1 to 4
of platform `docs/2026-12-23-by-cronch.md`.
-/
import Cronch.Goal
import Cronch.Answer
import Cronch.Quick
import Cronch.Request

open Lean Elab Tactic Meta

namespace Cronch

/-- The page of a goal. -/
def goalPage (cid : String) : String := s!"https://cronch.org/goals/{cid}"

/-- `cronch` closes the goal with the answer in `.cronch/answers/<goal>`, asking the node for one
first if there is none and this is the editor (or `cronch.pull` is set), then trying quick tactics
(`Cronch.quickProof`), whose proof is kept there as an answer too. The kernel checks the
answer in this file's environment; an answer it rejects is an error. With no answer, `cronch`
closes the goal as `sorry` does, with a warning that names it and links its page, and sends the
request written after it, if it ends in `post`: `bounty <amount>` or `task <amount> <seconds>`. -/
syntax (name := cronch) "cronch" (ppSpace ((&"bounty" (num <|> scientific)) <|>
  (&"task" (num <|> scientific) num)) (ppSpace &"post")?)? : tactic

/-- What an open goal offers, as code actions: a request, or sending the one written. -/
def suggestRequests (stx : Syntax) (r : Option Request) : TacticM Unit := do
  let o ← getOptions
  unless cronch.ask.get o do return
  match r with
  | none =>
    Lean.Meta.Tactic.TryThis.addSuggestions stx #["cronch bounty 10", "cronch task 1 600"]
      (header := s!"cronch: put it to others ({cronch.unit.get o}), then add `post` to send it:")
  | some r =>
    if !r.post then
      let text := (stx.reprint.getD "").trimAscii.toString
      Lean.Meta.Tactic.TryThis.addSuggestion stx s!"{text} post"
        (header := s!"cronch: send {r.describe (cronch.unit.get o)}:")

@[tactic cronch] def evalCronch : Tactic := fun stx => do
  let request ← Request.ofSyntax stx
  let goal ← getMainGoal
  unless ← isProp (← goal.getType) do
    throwError "cronch: the goal is not a proposition"
  let (xs, spec) ← closedSpec goal
  let us := specLevelParams spec (← Term.getLevelNames).reverse
  withGoal spec us fun cid summary objects => do
    let dir := System.FilePath.mk (cronch.answers.get (← getOptions)) / cid
    let mut answered ←
      if ← dir.pathExists then pure true
      else if ← mayAsk then ask cid objects dir
      else pure false
    let mut found := m!""
    if !answered && cronch.quick.get (← getOptions) then
      if let some (proof, tac) ← quickProof spec then
        discard <| saveAnswer spec us proof cid objects dir
        answered := true
        found := m!", found by `{tac}`"
    let file := System.FilePath.mk (cronch.requests.get (← getOptions)) / cid
    let sent ← if ← file.pathExists then some <$> IO.FS.readFile file else pure none
    if !answered && (sent.any (·.startsWith "task ")) && (← mayAsk) then
      answered ← poll cid objects file dir
    unless answered do
      logWarning m!"cronch: open goal {cid}\n{goalPage cid}"
      match sent, request with
      | some line, _ => logInfo m!"cronch: sent for {cid}: {line.trimAscii}"
      | none, some r =>
        if r.post then
          if ← mayAsk then send r cid objects file
          else logWarning m!"cronch: not sent: only the editor sends (or `cronch.pull`)"
        else suggestRequests stx request
      | none, none => suggestRequests stx none
      goal.admit
      return
    let (proof, c) ← addAnswer dir objects summary
    let value := mkAppN (.const proof (us.map mkLevelParam)) xs
    unless ← isDefEq (← inferType value) (← goal.getType) do
      throwError "cronch: {dir} proves{indentExpr (← inferType value)}\nnot the goal"
    goal.assign value
    logInfo m!"cronch: goal {cid} closed by {c}{found}, checked by Lean's kernel\n{goalPage cid}"
  replaceMainGoal []

end Cronch
