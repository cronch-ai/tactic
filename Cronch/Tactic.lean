/-
`by cronch`: in place of `sorry`, makes the Cronch goal at this point and closes it with its answer
if there is one, or with a proof a quick tactic finds, checked by Lean's kernel; otherwise prints
its CID and page, and leaves the goal open as `sorry` does. Build steps 1 to 3 of platform
`docs/2026-12-23-by-cronch.md`.
-/
module

public import Cronch.Goal
public import Cronch.Answer
public import Cronch.Cache
public import Cronch.Local
public import Cronch.Quick
public import Cronch.Tools

public meta section

open Lean Elab Tactic Meta

namespace Cronch

/-- `cronch` closes the goal with the answer in `.cronch/answers/<goal>`, asking the node for one
first if there is none and this is the editor (or `cronch.pull` is set), then trying quick tactics
(`Cronch.quickProof`), whose proof is kept there as an answer too. The kernel checks the
answer in this file's environment; an answer it rejects is an error. With no answer, `cronch`
closes the goal as `sorry` does, with a warning that names it and links its page. With
`cronch.name` off, a goal is named only to be looked up. `cronch [c₁, c₂]` also unfolds the
constants `cᵢ` in the quick tactics. -/
syntax (name := cronch) "cronch" (" [" ident,* "]")? : tactic

@[tactic cronch] def evalCronch : Tactic := fun stx => do
  let hints ← match stx with
    | `(tactic| cronch $[[$ids,*]]?) =>
      (ids.map (·.getElems) |>.getD #[]).mapM fun i => realizeGlobalConstNoOverloadWithInfo i
    | _ => throwUnsupportedSyntax
  -- What `cronch` itself does, naming the goal and checking its answer, isn't the proof's work:
  -- it has a `maxHeartbeats` of its own, and the declaration's doesn't count it. Each quick
  -- tactic has its own limit too.
  let heartbeats ← IO.getNumHeartbeats
  -- The tools the lakefile downloaded, unless the file names its own.
  let o ← withTools (← getOptions)
  try withOptions (fun _ => o) (withCurrHeartbeats (closeGoal hints))
  finally IO.setNumHeartbeats heartbeats
where closeGoal (hints : Array Name) : TacticM Unit := do
  let goal ← getMainGoal
  -- Before a quick tactic adds anything: what the next build starts from.
  let start ← getEnv
  -- The goal with its hypotheses, closed: what is named, asked, proved, and left open.
  let (goal, spec) ← closedGoal goal
  let us := specLevelParams spec (← Term.getLevelNames).reverse
  let o ← getOptions
  let answers := System.FilePath.mk (cronch.answers.get o)
  -- Tried once, when first needed.
  let tried ← IO.mkRef (none : Option (Option (Expr × TSyntax `tactic)))
  let quick : TacticM (Option (Expr × TSyntax `tactic)) := do
    if let some found ← tried.get then return found
    let found ← if cronch.quick.get o then quickProof spec hints else pure none
    tried.set (some found)
    return found
  -- A `maxHeartbeats` of its own, as is `addAnswer`'s: on Mathlib, finding an answer's lemmas in the
  -- file can use up the first.
  let close (value : Expr) (what : MessageData) : TacticM Unit := withCurrHeartbeats do
    unless ← isDefEq (← inferType value) (← goal.getType) do
      throwError "cronch: {what} proves{indentExpr (← inferType value)}\nnot the goal"
    goal.assign value
  let useAnswer (cid : String) (objects : System.FilePath) (summary : Json)
      (dir : System.FilePath) (found : MessageData) : TacticM Unit := do
    let (proof, c) ← withCurrHeartbeats (addAnswer dir objects summary)
    close (.const proof (us.map mkLevelParam)) m!"{dir}"
    if let some path ← cachePath spec us then
      rememberAnswer path answers start { goal := cid, construction := c, proof }
    logInfo m!"cronch: goal {cid} closed by {c}{found}, checked by Lean's kernel\n{goalPage cid}"
  -- Naming the goal takes seconds on Mathlib (exporting and translating all it uses). With
  -- `cronch.name` off, it is named only to look it up.
  -- With no translator, a goal can't be named at all.
  let found := (← translatorPath).isSome
  unless found && (cronch.name.get o || (← mayAsk) || (← answers.pathExists)) do
    let why := if found then m!"`cronch.name` is off"
      else m!"`{cronch.translate.get o}` is not installed"
    if let some (proof, tac) ← quick then
      close proof m!"`{← oneLine tac}`"
      logInfo m!"cronch: goal closed by `{← oneLine tac}`, not named ({why})"
      replaceMainGoal []
      return
    logWarning m!"cronch: open goal, not named ({why})"
    goal.admit
    replaceMainGoal []
    return
  let path ← if ← answers.pathExists then cachePath spec us else pure none
  if let some path := path then
    let before ← saveState
    try
      if let some c ← withCurrHeartbeats (recallAnswer path answers) then
        close (.const c.proof (us.map mkLevelParam)) m!"{path}"
        logInfo m!"cronch: goal {c.goal} closed by {c.construction}, checked by Lean's kernel\n\
          {goalPage c.goal}"
        replaceMainGoal []
        return
    catch _ => before.restore
  IO.FS.withTempDir fun tmp => do
    let first := tmp / "first"
    -- Named from the little its ID depends on, which is all an open goal needs. An answer is composed
    -- with everything the goal uses, exported after this.
    -- Why the node has no answer, if it was asked and has none.
    let refused ← IO.mkRef (none : Option String)
    let done ← withGoal spec us (whole := false) fun cid summary objects => do
      -- A kept answer that leaves the rest to the file needs nothing more of the goal's.
      if ← (answers / cid / "from-file").pathExists then
        useAnswer cid objects summary (answers / cid) m!""
        return true
      if ← (answers / cid).pathExists then return false
      if ← mayAsk then
        let some why ← ask cid objects first "one" | return false
        refused.set (some why)
      if let some (proof, tac) ← quick then
        if cronch.name.get o then return false
        close proof m!"`{← oneLine tac}`"
        logInfo m!"cronch: goal {cid} closed by `{← oneLine tac}`\n{goalPage cid}"
        return true
      logWarning m!"cronch: open goal {cid}\n{goalPage cid}{(← refused.get).getD ""}"
      goal.admit
      return true
    if done then return
    withGoal spec us (whole := true) fun cid summary objects => do
      let dir := answers / cid
      let mut answered ← dir.pathExists
      let mut why := (← refused.get).getD ""
      if !answered && (← mayAsk) && (← refused.get).isNone then
        -- Reading the file's half a million theorems isn't the work of what comes after it.
        let heartbeats ← IO.getNumHeartbeats
        let said ← askOnly cid objects dir first summary
        IO.setNumHeartbeats heartbeats
        why := said.getD ""
        if said.isNone then
          -- An answer just asked for that can't be used here is not kept, and the goal goes on as if
          -- there were none: only an answer the file keeps fails the build.
          let before ← saveState
          try
            useAnswer cid objects summary dir m!""
            return
          catch e =>
            before.restore
            IO.FS.removeDirAll dir
            why := s!"\nthe node's answer can't be used here: {← e.toMessageData.toString}"
      let mut found := m!""
      if !answered then
        if let some (proof, tac) ← quick then
          unless cronch.name.get o do
            close proof m!"`{← oneLine tac}`"
            logInfo m!"cronch: goal {cid} closed by `{← oneLine tac}`\n{goalPage cid}"
            return
          discard <| saveAnswer spec us proof cid objects dir
          answered := true
          found := m!", found by `{← oneLine tac}`"
      unless answered do
        logWarning m!"cronch: open goal {cid}\n{goalPage cid}{why}"
        goal.admit
        return
      useAnswer cid objects summary dir found
  replaceMainGoal []

end Cronch
