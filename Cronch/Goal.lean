/-
The Cronch goal at a point of a proof: the goal that translating the same file with `sorry` at
that point would make (protocol `spec/languages/lean4.md`, "Translation", the rule for
`sorryAx`), and its CID.
-/
module

public meta import Lean
public meta import LeanExport.Basic

public meta section

open Lean Meta

namespace Cronch

register_option cronch.translate : String := {
  defValue := "cronch-lean4-translate"
  descr := "The protocol's `cronch-lean4-translate` binary, by path or by name on PATH"
}

/-- The file `cronch.translate` names, by path or by name on `PATH`, if there is one. -/
def translatorPath : CoreM (Option System.FilePath) := do
  let cmd := cronch.translate.get (← getOptions)
  let path := (← IO.getEnv "PATH").getD ""
  let files := if cmd.contains '/' then [System.FilePath.mk cmd]
    else path.splitOn ":" |>.map fun d => System.FilePath.mk d / cmd
  files.findM? (·.pathExists)

/-- The built-ins (protocol `spec/languages/lean4.md`, "The Built-in Table"), then those that Lean's
kernel knows from 4.38 on (`lean4-facts.md`, Appendix B), which an earlier Lean may lack
(`builtinsOf`). The translator makes the language from them when the export declares them all. -/
def builtins : List Name := [
  ``Nat, ``Nat.zero, ``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
  ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
  ``Nat.shiftRight, ``String, ``String.ofList, ``Char, ``Char.ofNat, ``List, ``List.nil,
  ``List.cons, ``Bool, ``Bool.true, ``eagerReduce, ``Eq, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind,
  ``outParam, ``semiOutParam, ``optParam, ``autoParam, ``propext, ``Quot.sound, ``Classical.choice,
  ``Not, ``Ne, ``GT.gt, ``LT.lt, ``GE.ge, ``LE.le, ``False,
  ``Array.mk, ``ByteArray, ``ByteArray.size, `ByteArray.getAsNat!, ``UInt8, ``UInt8.ofNat]

/-- The built-ins this Lean has. -/
def builtinsOf (env : Environment) : List Name := builtins.filter env.contains

/-- The version of the export format this Lean writes, from the first line of an export: what
`cronch-compose` is told, so that it writes what this Lean reads. -/
def exportFormat : IO String := do
  let env ← mkEmptyEnvironment
  let (out, _) ← IO.FS.withIsolatedStreams <| LeanExport.M.run env LeanExport.dumpMetadata
  IO.ofExcept do
    let line ← Json.parse ((out.splitOn "\n").headD "")
    (← (← line.getObjVal? "meta").getObjVal? "format").getObjValAs? String "version"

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

/-- The declaration that adds `ci`, one of the constants `find?` finds: with its whole mutual group for an
inductive type, none for what adding another makes (constructors, recursors). -/
def declOf (find? : Name → Option ConstantInfo) (ci : ConstantInfo) : Option Declaration :=
  match ci with
  | .defnInfo v => some (.defnDecl v)
  | .thmInfo v => some (.thmDecl v)
  | .axiomInfo v => some (.axiomDecl v)
  | .opaqueInfo v => some (.opaqueDecl v)
  | .inductInfo v => some <| .inductDecl v.levelParams v.numParams (v.all.filterMap fun n =>
      match find? n with
      | some (.inductInfo i) =>
        let ctors := i.ctors.filterMap fun c =>
          (find? c).map fun c => ({ name := c.name, type := c.type } : Constructor)
        -- from Lean 4.38 the type also says what the kernel worked out about it: `i` has it
        some ({ i with name := n, type := i.type, ctors } : InductiveType)
      | _ => none) v.isUnsafe
  | _ => none

/-- `k` with the constants `names` of those `own` finds, each after the ones it uses. Each is
begun once: a type and its constructors use each other, as do mutual definitions. -/
partial def addOwn (own : Name → Option ConstantInfo) (names : List Name) (k : Kernel.Environment) :
    Except Kernel.Exception Kernel.Environment :=
  (·.2) <$> go names ({}, k)
where
  go (names : List Name) (s : NameSet × Kernel.Environment) :
      Except Kernel.Exception (NameSet × Kernel.Environment) :=
    names.foldlM (init := s) fun (begun, k) n => do
      if begun.contains n || (k.find? n).isSome then return (begun, k)
      let some ci := own n | return (begun, k)
      let begun := begun.insert n
      match ci with
      | .ctorInfo v => return ← go [v.induct] (begun, k)
      | .recInfo v => return ← go v.all (begun, k)
      | _ => pure ()
      let ctorTypes := match ci with
        | .inductInfo v => v.all.flatMap fun i => match own i with
            | some (.inductInfo i) => i.ctors.flatMap fun c =>
                (own c).map (·.type.getUsedConstants.toList) |>.getD []
            | _ => []
        | _ => []
      let (begun, k) ← go (ci.getUsedConstantsAsSet.toList ++ ctorTypes) (begun, k)
      if (k.find? n).isSome then return (begun, k)
      match declOf own ci with
      | some d => return (begun, ← k.addDeclWithoutChecking d)
      | none => return (begun, k)

/-- A `module` file's imports, with their private parts, loaded once. -/
initialize privateImports : IO.Ref (Option Environment) ← IO.mkRef none

/-- The file's environment as a fill sees it. A `module` file sees only what its imports export,
so their theorems have no proofs there, and exporting the goal from it would write them as
axioms: another goal. So its imports are loaded once more with their private parts, as a fill
loads them, and the file's own declarations are added. -/
def fillEnv (env : Environment) : IO Environment := do
  unless env.header.isModule do return env
  let base ← match ← privateImports.get with
    | some e => pure e
    | none =>
      let e ← importModules env.imports {} (level := .private) (leakEnv := true)
      privateImports.set (some e)
      pure e
  let env := env.setExporting false
  let names := env.constants.map₂.foldl (fun ns n _ => n :: ns) []
  match addOwn env.toKernelEnv.find? names base.toKernelEnv with
  | .ok k => return Environment.ofKernelEnv k
  | .error _ => throw <| IO.userError "cronch: can't add this file's declarations to its imports"

/-- The environment to read the file's constants in: a `module` file's own shows its imports'
theorems as axioms, and hides the bodies of some definitions. -/
def readEnv : CoreM Environment := do fillEnv (← getEnv)

/-- The constants added with `ci`, itself included: for an inductive type, a constructor or a
recursor, the types defined together, their constructors and recursors. -/
def addedWith (env : Environment) (recursors : NameMap NameSet) (ci : ConstantInfo) :
    List ConstantInfo :=
  let all := match ci with
    | .inductInfo v => v.all
    | .ctorInfo v => match env.find? v.induct with | some (.inductInfo i) => i.all | _ => []
    | .recInfo v => v.all
    | _ => []
  if all.isEmpty then [ci] else all.flatMap fun n =>
    let ctors := match env.find? n with | some (.inductInfo i) => i.ctors | _ => []
    let recs := (recursors.get? n).map (·.toList) |>.getD []
    (n :: ctors ++ recs).filterMap env.find?

/-- The constants of `ci` and those added with it; of a theorem, its statement's alone unless
`proof`. -/
def usedBy (env : Environment) (recursors : NameMap NameSet) (ci : ConstantInfo) (proof : Bool) :
    Array Name :=
  match ci with
  | .thmInfo v => if proof then v.type.getUsedConstants ++ v.value.getUsedConstants
    else v.type.getUsedConstants
  | _ => (addedWith env recursors ci).foldl (init := #[]) fun ns c =>
      let ns := ns ++ c.type.getUsedConstants
      match c with
      | .recInfo v => v.rules.foldl (fun ns r => ns ++ r.rhs.getUsedConstants) ns
      | c => match c.value? (allowOpaque := true) with
        | some v => ns ++ v.getUsedConstants
        | none => ns

/-- The theorems that naming `aux` needs the proofs of. The translation cites a theorem by its proof
in a definition, and by its statement anywhere else (protocol `spec/languages/lean4.md`,
"Translation"), so these are the ones a definition uses. `whole` holds what is exported already. -/
def proofsFor (env : Environment) (recursors : NameMap NameSet) (whole : NameHashSet) (aux : Name) :
    NameSet := Id.run do
  let mut proofs : NameSet := ({} : NameSet).insert aux
  let mut seen : NameHashSet := {}
  let mut todo : Array (Name × Bool) := #[(aux, true)]
  while !todo.isEmpty do
    let (n, proof) := todo.back!
    todo := todo.pop
    if whole.contains n then continue
    let some ci := env.find? n | continue
    let isThm := ci matches .thmInfo _
    if isThm && proof then
      if proofs.contains n && n != aux then continue
      proofs := proofs.insert n
    else
      if seen.contains n then continue
      for c in if isThm then [ci] else addedWith env recursors ci do seen := seen.insert c.name
    for c in usedBy env recursors ci proof do todo := todo.push (c, !isThm)
  return proofs

/-- Exports the built-ins with all they lead to, which the translator makes the language from, then
each of `auxes` with what its goal's ID depends on: a theorem that is cited by its statement has the
statement in place of its proof, so nothing of the proof is exported. The goal is the same as
`LeanExport.dumpEnv`'s, from about a quarter of the lines on Mathlib. Only the goal: the
constructions of those theorems are not theirs. -/
partial def dumpGoals (env : Environment) (auxes : List Name) : IO Unit := do
  let empty := (← mkEmptyEnvironment).toKernelEnv
  let begun ← IO.mkRef ({} : NameHashSet)
  LeanExport.M.run env do
    LeanExport.initState env
    LeanExport.dumpMetadata
    for b in builtinsOf env do LeanExport.dumpConstant b
    let recursors := (← get).recursorMap
    let whole := (← get).visitedConstants
    let proofs : NameSet := auxes.foldl (init := {}) fun ps aux =>
      (proofsFor env recursors whole aux).foldl (init := ps) NameSet.insert
    -- What a constant uses goes before it, so `dumpConstant` has only the constant left to write.
    let rec go (n : Name) : LeanExport.M Unit := do
      if (← get).visitedConstants.contains n || (← begun.get).contains n then return
      let some ci := env.find? n | throw <| IO.userError s!"cronch: no constant {n}"
      begun.modify fun s => (addedWith env recursors ci).foldl (·.insert ·.name) s
      let proof := proofs.contains n
      for c in usedBy env recursors ci proof do go c
      match ci, proof with
      | .thmInfo v, false =>
        let .ok k := empty.addDeclWithoutChecking (.thmDecl { v with value := v.type })
          | throw <| IO.userError s!"cronch: can't export the statement of {n}"
        withReader (fun c => { c with env := .ofKernelEnv k }) (LeanExport.dumpConstant n)
      | _, _ => LeanExport.dumpConstant n
    modify ({ · with ignoreMissing := true })
    for aux in auxes do go aux

/-- `dumpGoals` of `aux` alone. -/
def dumpGoal (env : Environment) (aux : Name) : IO Unit := dumpGoals env [aux]

/-- `dumpGoal` in this process, which imports what a `module` file does but is none, so it sees their
private parts: run by `dumpGoalApart`, with the file's own constants in the file `CRONCH_OWN`.
Writes to the file `CRONCH_OUT`: printed, the lines would be a message, which Lean lays out slowly. -/
def dumpGoalHere (aux : Name) : CoreM Unit := do
  let some own ← IO.getEnv "CRONCH_OWN" | throwError "cronch: no CRONCH_OWN"
  let some out ← IO.getEnv "CRONCH_OUT" | throwError "cronch: no CRONCH_OUT"
  let (data, _) ← readModuleData own
  let known : NameMap ConstantInfo := data.constants.foldl (fun m c => m.insert c.name c) {}
  match addOwn known.find? data.constNames.toList (← getEnv).toKernelEnv with
  | .ok k =>
    let h ← IO.FS.Handle.mk out .write
    discard <| IO.setStdout (.ofHandle h)
    dumpGoal (Environment.ofKernelEnv k) aux
    h.flush
  | .error _ => throwError "cronch: can't add the file's declarations to its imports"

/-- The compiled libraries of this package that this process has loaded, in the order they were:
without them another process interprets the tactic, many times slower. Empty where `/proc` isn't. -/
def ownLibraries : IO (Array String) := do
  try
    let maps ← IO.FS.readFile "/proc/self/maps"
    return maps.splitOn "\n" |>.foldl (init := #[]) fun libs line =>
      let path := (line.dropWhile (· != '/')).toString
      if (path.splitOn "/libcronch_").length > 1 && path.endsWith ".so" && !libs.contains path then
        libs.push path else libs
  catch _ => return #[]

/-- What `dumpGoal` writes for `aux` of the `module` file whose environment is `env`, from a Lean
process of its own; none if that fails. This process has the imports loaded without their private
parts. Loading them again beside those, as `fillEnv` does, takes 8 GB with Mathlib, since Lean
copies the files it can't map to their address twice. A new process maps them. -/
def dumpGoalApart (env : Environment) (aux : Name) : IO (Option String) := do
  let env := env.setExporting false
  let constants := env.constants.map₂.foldl (fun cs _ c => cs.push c) #[]
  try IO.FS.withTempDir fun dir => do
    let own := dir / "own.olean"
    saveModuleData own env.mainModule {
      isModule := false, imports := #[], constNames := constants.map (·.name), constants
      extraConstNames := #[], entries := #[] }
    let file := dir / "goal.lean"
    let imports := env.imports.toList.map fun i => s!"import {i.module}\n"
    IO.FS.writeFile file <| String.join imports ++
      s!"import Cronch.Goal\n#eval Cronch.dumpGoalHere `{aux}\n"
    let lines := dir / "goal.ndjson"
    let out ← IO.Process.output {
      cmd := (← IO.appPath).toString, args := (← ownLibraries).map (s!"--load-dynlib={·}") |>.push file.toString
      env := #[("CRONCH_OWN", some own.toString), ("CRONCH_OUT", some lines.toString)] }
    if out.exitCode != 0 then return none
    return some (← IO.FS.readFile lines)
  catch _ => return none

/-- The `lean4export` lines of a theorem named `aux` of type `spec` whose value is `value`, or
`sorry`, with the built-ins and every constant they use: unless `whole`, by `dumpGoal`. -/
def exportSpec (spec : Expr) (us : List Name) (aux : Name) (value : Option Expr := none)
    (whole := true) : MetaM String := do
  let value ← match value with | some v => pure v | none => mkSorry spec false
  -- A goal may be a type of data, such as `{ f : List Nat → List Nat // ... }`, whose
  -- construction is a program. It is still exported as a theorem, which translation makes a goal
  -- and its construction; Lean's kernel takes only propositions as theorems, so it isn't checked
  -- here. The answer is checked when it is added, as a definition.
  let prop ← isProp spec
  withoutModifyingEnv do
    -- Not the file's own `sorry`, so not warned of.
    withOptions (fun o => (warn.sorry.set o false) |> (debug.skipKernelTC.set · !prop)) do
      addDecl <| .thmDecl { name := aux, levelParams := us, type := spec, value }
    if !whole && (← getEnv).header.isModule && (← privateImports.get).isNone then
      if let some out ← dumpGoalApart (← getEnv) aux then return out
    let env ← fillEnv (← getEnv)
    -- Exporting all a Mathlib goal uses allocates a lot, which Lean counts as heartbeats; it isn't
    -- elaboration, so they are given back, or the next step of `cronch` runs out.
    let heartbeats ← IO.getNumHeartbeats
    let (out, _) ← IO.FS.withIsolatedStreams <|
      if whole then LeanExport.dumpEnv env (builtinsOf env ++ [aux]) else dumpGoal env aux
    IO.setNumHeartbeats heartbeats
    return out

/-- The file's name of a constant `exportFromFile` exported: a theorem's is under
`_cronch_from_file`. -/
def fromFileName (n : Name) : Name := n.replacePrefix `_cronch_from_file .anonymous

/-- The `lean4export` lines of the file's constants `names`, with the built-ins and what their
objects depend on (`dumpGoals`), a theorem's proof left out: in its place is a theorem of the same
statement whose value is `sorry`, whose translation makes the same goal. What an answer's proof
links to and the file has is translated from the file this way, not read from the answer
(`saveAnswer`, `addAnswer`). A name the file lacks is skipped. -/
def exportFromFile (names : List Name) : MetaM String := do
  withoutModifyingEnv do
    let env ← fillEnv (← getEnv)
    let mut roots := #[]
    for n in names do
      match env.find? n with
      | some (.thmInfo v) =>
        let stub := `_cronch_from_file ++ n
        let prop ← isProp v.type
        let value ← mkSorry v.type false
        withOptions (fun o => (warn.sorry.set o false) |> (debug.skipKernelTC.set · !prop)) do
          addDecl <| .thmDecl { name := stub, levelParams := v.levelParams, type := v.type, value }
        roots := roots.push stub
      | some _ => roots := roots.push n
      | none => pure ()
    let env ← fillEnv (← getEnv)
    let heartbeats ← IO.getNumHeartbeats
    let (out, _) ← IO.FS.withIsolatedStreams (dumpGoals env roots.toList)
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
`sorry` alone has one goal, its own, which is also its hole. Unless `whole`, only what the goal links
is made (`dumpGoal`): enough to name it and ask for it, not to compose an answer. -/
def withGoal [Monad m] [MonadFinally m] [MonadLiftT IO m] [MonadLiftT MetaM m]
    (spec : Expr) (us : List Name)
    (k : (goal : String) → (summary : Json) → (objects : System.FilePath) → m α)
    (whole := true) : m α := do
  let aux := `_cronch_goal
  withTranslation (← liftM (exportSpec spec us aux (whole := whole))) fun summary objects => do
    match summary.getObjValD "refs" |>.getObjValD aux.toString with
    | .arr #[.str "value", _, .str g] => k g summary objects
    | r => liftM (m := MetaM) <|
      throwError "cronch: no goal for the statement in the translator's summary: {r}"

end Cronch
