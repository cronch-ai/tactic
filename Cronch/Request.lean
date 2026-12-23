/-
A goal no one has answered yet, put to people and agents: a bounty (`exchange/v1`), public, or a
private task (a signed `solve` the node runs as a `jobs/v1` job, offered to no one else). Each is
asked for in the source, `cronch bounty 10 post` or `cronch task 1 600 post`, and sent at most once
per goal: what was sent is kept in `.cronch/requests/<goal>`.
-/
import Lean
import Cronch.Answer

open Lean

namespace Cronch

register_option cronch.requests : String := {
  defValue := ".cronch/requests"
  descr := "The directory of the bounties and tasks sent, one file per goal, named by its CID. \
    Keep it in the repository, as `cronch.answers` is, so no one sends a request twice"
}

register_option cronch.key : String := {
  defValue := ""
  descr := "The file of the key that signs bounties and tasks; empty is `$HOME/.cronch/key`. \
    The helper makes one there if there is none"
}

register_option cronch.unit : String := {
  defValue := "budget/v1:iso4217_usd_e6"
  descr := "The unit (`budget/v1`) of a bounty's price and a task's limit. `cronch bounty 10` \
    is 10 of its currency: 10000000 of `budget/v1:iso4217_usd_e6`"
}

register_option cronch.checkers : String := {
  defValue := ""
  descr := "The checkers a bounty's answers must all pass: their programs' CIDs, separated by \
    spaces. A bounty needs at least one"
}

/-- What `cronch` is asked to send for its goal if it stays open: a bounty of `amount`, or a task
limited to `amount` and `seconds`, both counted in `cronch.unit`. `post` says to send it. -/
inductive Request where
  | bounty (amount : Nat) (post : Bool)
  | task (amount seconds : Nat) (post : Bool)

def Request.post : Request → Bool
  | .bounty _ p | .task _ _ p => p

/-- The quantum of `unit` per whole one: `10^k` for a money unit `..._e<k>` (budget/v1), else 1. -/
def perOne (unit : String) : Nat :=
  match unit.splitOn "_e" with
  | _ :: rest@(_ :: _) => match rest.getLast!.toNat? with | some k => 10 ^ k | none => 1
  | _ => 1

/-- The number `x`, `10` or `0.5`, as a count of `unit`'s quantum, if it is a whole count. -/
def quanta (unit : String) (x : Syntax) : Option Nat := do
  if let some n := x.isNatLit? then return n * perOne unit
  -- `m * 10^e`, or `m / 10^e` when `neg`.
  let (m, neg, e) ← x.isScientificLit?
  let n := m * perOne unit
  if !neg then some (n * 10 ^ e) else if n % 10 ^ e == 0 then some (n / 10 ^ e) else none

/-- The leaves of `stx`: its atoms and literals, in order. -/
partial def leaves (stx : Syntax) : Array Syntax :=
  match stx with
  | .node _ k args =>
    if k == scientificLitKind || k == numLitKind then #[stx] else args.flatMap leaves
  | .atom .. => #[stx]
  | _ => #[]

/-- The request of `cronch bounty <amount> [post]` or `cronch task <amount> <seconds> [post]`. -/
def Request.ofSyntax (stx : Syntax) : CoreM (Option Request) := do
  let unit := cronch.unit.get (← getOptions)
  let amount x := match quanta unit x with
    | some n => pure n
    | none => throwErrorAt x "cronch: {x} isn't a whole count of {unit}"
  match (leaves stx).toList.drop 1 with
  | [] => return none
  | .atom _ "bounty" :: x :: rest => return some (.bounty (← amount x) (post rest))
  | .atom _ "task" :: x :: s :: rest => return some (.task (← amount x) (s.isNatLit?.getD 0) (post rest))
  | _ => throwErrorAt stx "cronch: not a request"
where post : List Syntax → Bool
  | [.atom _ "post"] => true
  | _ => false

def Request.describe (unit : String) : Request → String
  | .bounty a _ => s!"a bounty of {a} {unit}"
  | .task a s _ => s!"a private task limited to {a} {unit} and {s} s"

/-- The key file: `cronch.key`, or `$HOME/.cronch/key`. -/
def keyFile : CoreM String := do
  let k := cronch.key.get (← getOptions)
  if !k.isEmpty then return k
  let some home ← IO.getEnv "HOME" | throwError "cronch: set cronch.key, there is no $HOME"
  return s!"{home}/.cronch/key"

/-- Runs the helper; its output, or a warning and `none`. -/
def helper (args : Array String) : CoreM (Option String) := do
  let o ← getOptions
  let out ← IO.Process.output { cmd := cronch.helper.get o, args }
  if out.exitCode != 0 then
    logWarning m!"cronch: {args[0]!} failed: {out.stderr}"
    return none
  return some out.stdout.trimAscii.toString

/-- Sends `r` for `goal` and keeps what was sent in `file`. -/
def send (r : Request) (goal : String) (objects : System.FilePath) (file : System.FilePath) :
    CoreM Unit := do
  let o ← getOptions
  let common := #[cronch.node.get o, goal, objects.toString, file.toString, ← keyFile,
    cronch.unit.get o]
  match r with
  | .bounty a _ =>
    let checkers := (cronch.checkers.get o).splitOn " " |>.filter (!·.isEmpty)
    if checkers.isEmpty then
      logWarning m!"cronch: set `cronch.checkers` to the checkers whose answers the bounty pays for"
      return
    if let some line ← helper (#["bounty"] ++ common ++ #[toString a] ++ checkers.toArray) then
      logWarning m!"cronch: posted {r.describe (cronch.unit.get o)} for {goal}: {line}"
  | .task a s _ =>
    if let some line ← helper (#["task"] ++ common ++ #[toString a, toString (s * 1000)]) then
      logWarning m!"cronch: started {r.describe (cronch.unit.get o)} for {goal}: {line}"

/-- Asks the node about the task kept in `file`; whether `dir` now has the answer. -/
def poll (goal : String) (objects file dir : System.FilePath) : CoreM Bool := do
  let some out ← helper #["poll", cronch.node.get (← getOptions), goal, objects.toString,
    file.toString, ← keyFile, dir.toString] | return false
  unless out.startsWith "answered " do
    logWarning m!"cronch: the task for {goal}: {out}"
  return out.startsWith "answered "

end Cronch
