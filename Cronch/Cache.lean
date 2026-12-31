/-
What a build remembers of an answer it checked, so that the next one needn't name the goal and
compose the answer again: seconds for each goal on Mathlib. It is the declarations the answer added
to the file, in `.lake/cronch/`, under a key made of all that the goal and its name come from.

Lean's kernel checks the declarations again each time, and none may be an axiom, so nothing here has
to be trusted: a wrong file can fail to close the goal, and then `cronch` does all the work as if
there were none.
-/
module

public meta import Lean
public import Cronch.Goal

public meta section

open Lean

namespace Cronch

register_option cronch.cache : String := {
  defValue := ".lake/cronch"
  descr := "The directory where `cronch` keeps what it checked, to build faster next time. Empty: \
    nowhere"
}

set_option compiler.extract_closed false in
/-- A hash of the modules the file imports, from the traces Lake writes beside them, or none if one
has none. Lean's own have none, and come with its version. `Cronch` is left out: its trace changes
with every answer of the project.

`hash Lean.githash` must be computed here: taken out as a constant of the compiled module, it isn't
set when a `module` file runs the tactic, and reading it crashes Lean. -/
def importsHash (env : Environment) : IO (Option UInt64) := do
  let path ← searchPathRef.get
  let mut roots : NameMap System.FilePath := {}
  let mut h := hash Lean.githash
  for m in env.header.moduleNames do
    let root := m.getRoot
    if [`Init, `Std, `Lean, `Lake, `LeanExport].contains root || m == `Cronch then continue
    let dir ← match roots.find? root with
      | some dir => pure dir
      | none =>
        let some olean ← path.findWithExt "olean" root | return none
        let dir := olean.parent.getD ""
        roots := roots.insert root dir
        pure dir
    try h := mixHash h (hash (← IO.FS.readFile (modToFilePath dir m "trace")))
    catch _ => return none
  return some h

/-- A hash of `spec` and of the file's own constants it reaches: with the imports, all that the
goal's name comes from. -/
def specHash (env : Environment) (spec : Expr) (us : List Name) : UInt64 := Id.run do
  let env := env.setExporting false
  let mut h := mixHash (hash spec) (hash us)
  let mut seen : NameSet := {}
  let mut todo := spec.getUsedConstants.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n || (env.getModuleIdxFor? n).isSome then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    h := mixHash h (mixHash (hash n) (mixHash (hash c.type) (hash (c.value? (allowOpaque := true)))))
    let group := match c with
      | .inductInfo v => v.all ++ v.ctors
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | _ => []
    todo := group ++ c.getUsedConstantsAsSet.toList ++ todo
  return h

/-- A hash of the files of the answer in `dir`. -/
def answerHash (dir : System.FilePath) : IO UInt64 := do
  let files := (← dir.readDir).qsort (·.fileName < ·.fileName)
  files.foldlM (init := 7) fun h f =>
    return mixHash h (mixHash (hash f.fileName) (hash (← IO.FS.readBinFile f.path)))

/-- Where what is remembered of the goal `spec` is, or none where nothing can be: with no
`cronch.cache`, no `.lake` to put it in, or no way to tell that an import or the translator changed.
Nothing is remembered of a goal that is a type of data: its answer is a program, to be compiled
too. -/
def cachePath (spec : Expr) (us : List Name) : MetaM (Option System.FilePath) := do
  unless ← Meta.isProp spec do return none
  let dir := System.FilePath.mk (cronch.cache.get (← getOptions))
  if dir.toString.isEmpty then return none
  unless ← (dir.parent.getD ".").isDir do return none
  let some translator ← translatorPath | return none
  let tool ← translator.metadata
  let env ← getEnv
  let some imports ← importsHash env | return none
  let key := mixHash (mixHash imports (specHash env spec us)) <|
    mixHash (hash translator.toString) (mixHash (hash s!"{repr tool.modified}") (hash tool.byteSize))
  -- One entry for each goal of each declaration: `rememberAnswer` replaces the last one.
  let place := mixHash (mixHash (hash env.mainModule) (hash env.asyncPrefix?)) (hash spec)
  return some (dir / s!"{place}-{key}")

/-- What `cronch` says of a goal it closed: the goal's CID and the construction's. -/
structure Closed where
  goal : String
  construction : String
  proof : Name

/-- The answer remembered at `path`, if the project still has it unchanged in `answers`, its
declarations added for the kernel to check. The environment is as it was if there is none. -/
def recallAnswer (path answers : System.FilePath) : CoreM (Option Closed) := do
  let note := path.addExtension "txt"
  unless ← note.pathExists do return none
  let before ← getEnv
  try
    let [goal, construction, answer] := (← IO.FS.readFile note).splitOn "\n" | return none
    let dir := answers / goal
    unless ← dir.isDir do return none
    unless toString (← answerHash dir) == answer do return none
    -- The memory the file is mapped to is never freed: the environment now points into it.
    let (data, _) ← readModuleData (path.addExtension "olean")
    let known : NameMap ConstantInfo := data.constants.foldl (fun m c => m.insert c.name c) {}
    for n in data.extraConstNames do executeReservedNameAction n
    withOptions (Elab.async.set · false) do
      for c in data.constants do
        if (← getEnv).contains c.name then continue
        if c matches .axiomInfo _ then throwError "cronch: {c.name} is an axiom"
        if let some d := declOf known.find? c then addDecl d
    let some proof := data.constNames.back? | return none
    return some { goal, construction, proof }
  catch _ =>
    setEnv before
    return none

/-- Remembers at `path` the answer in `answers` that closed a goal: the constants that its proof
reaches and `before` doesn't have, each after those it uses. Failing to is not an error. -/
partial def rememberAnswer (path answers : System.FilePath) (before : Environment) (c : Closed) :
    CoreM Unit := do
  let env := (← getEnv).setExporting false
  let rec visit (n : Name) (s : NameSet × Array Name × Array ConstantInfo) :
      NameSet × Array Name × Array ConstantInfo := Id.run do
    let (seen, _, _) := s
    if seen.contains n || before.contains n then return s
    let some ci := env.find? n | return s
    let mut s := (seen.insert n, s.2)
    -- `foo.eq_1` is Lean's to make, under a name an answer can't add.
    if isReservedName env n then return (s.1, s.2.1.push n, s.2.2)
    let group := match ci with
      | .inductInfo v => v.all ++ v.ctors
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | _ => []
    for m in group ++ ci.getUsedConstantsAsSet.toList do s := visit m s
    return (s.1, s.2.1, s.2.2.push ci)
  try
    let (_, reserved, constants) := visit c.proof ({}, #[], #[])
    let some dir := path.parent | return
    IO.FS.createDirAll dir
    -- Written whole under another name, then renamed: another build may be reading it.
    let part := path.addExtension s!"{← IO.Process.getPID}"
    saveModuleData part (← getEnv).mainModule {
      isModule := false, imports := #[], constNames := constants.map (·.name), constants
      extraConstNames := reserved, entries := #[] }
    IO.FS.rename part (path.addExtension "olean")
    let answer ← answerHash (answers / c.goal)
    IO.FS.writeFile part s!"{c.goal}\n{c.construction}\n{answer}"
    IO.FS.rename part (path.addExtension "txt")
    let some name := path.fileName | return
    for f in ← dir.readDir do
      if f.fileName.startsWith ((name.splitOn "-").headD name ++ "-") && !f.fileName.startsWith name then
        IO.FS.removeFile f.path
  catch _ => pure ()

end Cronch
