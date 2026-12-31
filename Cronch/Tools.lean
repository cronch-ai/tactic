/-
The tools the tactic runs, where this package's lakefile puts them: the protocol's
`cronch-lean4-translate` and `cronch-compose` and the `cronch` helper, in
`.lake/protocol-<version>/` of this package (the version `protocol-release` pins). An option the
file sets wins; then these; then the option's default, a name on `PATH`.
-/
module

public meta import Lean
public import Cronch.Goal
public import Cronch.Answer

public meta section

open Lean

namespace Cronch

/-- This package's folder, found from where `Cronch`'s `.olean` is:
`<package>/.lake/build/lib/lean/Cronch.olean`. -/
def packageDir : IO (Option System.FilePath) := do
  try
    let olean ← findOLean `Cronch
    return olean.parent >>= (·.parent) >>= (·.parent) >>= (·.parent) >>= (·.parent)
  catch _ => return none

/-- `o` with each tool option the file doesn't set naming the tool the lakefile downloaded, where
there is one. -/
def withTools (o : Options) : IO Options := do
  let some pkg ← packageDir | return o
  let release := pkg / "protocol-release"
  unless ← release.pathExists do return o
  let some version := (← IO.FS.readFile release).splitOn "\n" |>.head? | return o
  let dir := pkg / ".lake" / s!"protocol-{version.trimAscii}"
  let mut o := o
  for (opt, file) in [(cronch.translate.name, "cronch-lean4-translate"),
      (cronch.compose.name, "cronch-compose"), (cronch.helper.name, "cronch")] do
    let path := dir / file
    if !o.contains opt && (← path.pathExists) then
      o := o.set opt path.toString
  return o


/-- `answers_stamp%`: a hash of every file under `.cronch/answers`, the answers of the project being
built (Lake runs Lean in its folder). `Cronch` states it, so a change of answer changes what
`Cronch` exports, and Lake rebuilds every file that imports it, which it doesn't for a module
rebuilt the same. -/
elab "answers_stamp%" : term => do
  let dir : System.FilePath := ".cronch/answers"
  let mut h : UInt64 := 7
  if ← dir.isDir then
    let files ← (← dir.walkDir).filterM fun p => return !(← p.isDir)
    for p in files.qsort (·.toString < ·.toString) do
      h := mixHash (mixHash h (hash p.toString)) (hash (← IO.FS.readBinFile p))
  return mkNatLit h.toNat

end Cronch
