import Lake
open Lake DSL System

package cronch where
  version := v!"0.17.2"

/-- The answers of the project that uses `by cronch` (`.cronch/answers` in the workspace's root
folder), as a build input: adding, changing or removing an answer rebuilds every file that imports
`Cronch`, and a build with no change replays. With no such folder, there is nothing to read. -/
target answers : Array FilePath := do
  let dir := (← getRootPackage).dir / ".cronch" / "answers"
  if ← dir.isDir then inputDir dir (text := false) (fun _ => true)
  else return .pure #[]

/-- The tools the tactic runs, put where it looks for them (`Cronch.Tools`), so that the one
`[[require]]` is all a project needs: the protocol's `cronch-lean4-translate` and `cronch-compose`
at the release `protocol-release` pins, each checked against its SHA-256, and this release's
`cronch` helper. Downloaded once, on x86-64 Linux, where they are built. Elsewhere, or offline,
`by cronch` runs without them, as it does when none is installed. -/
target tools : Unit := do
  let some pkg ← findPackageByName? `cronch | error "cronch: no package `cronch`"
  let release ← inputTextFile (pkg.dir / "protocol-release")
  release.mapM fun _ => do
    unless System.Platform.target.startsWith "x86_64" && (System.Platform.target.splitOn "-").contains "linux" do
      return
    -- Run by hand, not with Lake's `proc`, which fails the build when a command does.
    let run (cmd : String) (args : Array String) : JobM (Option String) := do
      let out ← IO.Process.output { cmd, args }
      if out.exitCode == 0 then return some out.stdout
      logWarning s!"cronch: `{cmd} {" ".intercalate args.toList}` failed, so `by cronch` runs \
        without the tools it would download, as with none installed:\n{out.stderr}"
      return none
    let some dir ← run "sh" #[(pkg.dir / "scripts" / "protocol.sh").toString] | return
    -- The package being developed has no release of its own yet: its tests use a build of helper/.
    if (← getRootPackage).baseName == pkg.baseName then return
    let bin := FilePath.mk dir.trimAscii.toString / "cronch"
    if ← bin.pathExists then return
    let part := bin.addExtension "part"
    let url := s!"https://github.com/cronch-ai/tactic/releases/download/v{pkg.version}/cronch-{pkg.version}-x86_64-linux"
    let some _ ← run "curl" #["-fsSL", "-o", part.toString, url] | return
    let some _ ← run "chmod" #["+x", part.toString] | return
    IO.FS.rename part bin

/-- The tactic's modules. -/
lean_lib CronchTactic where
  roots := #[`Cronch.Tactic]
  globs := #[.submodules `Cronch]
  -- Run as native code, not interpreted: finding an answer's lemmas reads every theorem the file
  -- imports, half a million with Mathlib.
  precompileModules := true
  moreLinkArgs := #["-lLeanExport"]

/-- `import Cronch`: the tactic, after the tools are downloaded, rebuilt with every file that
imports it when an answer changes (`Cronch.answersStamp`). Its modules aren't: they don't read
the answers. -/
@[default_target]
lean_lib Cronch where
  roots := #[]
  globs := #[.one `Cronch]
  precompileModules := true
  moreLinkArgs := #["-lLeanExport"]
  needs := #[answers, tools]

/-- The helper the lakefile downloaded, or else the one on `PATH`, for a project whose only
`cronch` is the download. -/
def helper : ScriptM String := do
  let mut cmd := "cronch"
  if let some pkg ← findPackageByName? `cronch then
    let version := (← IO.FS.readFile (pkg.dir / "protocol-release")).splitOn "\n" |>.head!.trimAscii
    let bin := pkg.dir / ".lake" / s!"protocol-{version}" / "cronch"
    if ← bin.pathExists then cmd := bin.toString
  return cmd

/-- `lake script run cronch/login`: `cronch login` with `helper`. -/
script login (args) do
  let child ← IO.Process.spawn { cmd := ← helper, args := #["login"] ++ args.toArray }
  return (← child.wait)

/-- `lake script run cronch/key`: `cronch key` with `helper`, this machine's public key, for an
agent to register through cronch.org's MCP (`register_key`) in place of logging in. -/
script key do
  let child ← IO.Process.spawn { cmd := ← helper, args := #["key"] }
  return (← child.wait)
