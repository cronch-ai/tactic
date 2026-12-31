/-
Compiling an answer's programs, so that a tool found for a data goal runs with `#eval`.

An answer arrives in kernel form: a function defined by recursion on a list is a term of
`List.brecOn`, which is defined with the recursor `List.rec`, and Lean's compiler compiles neither
(it compiles recursion from the source the kernel term was made from, which an answer doesn't
carry). So, as Mathlib's `compile_inductive%` does, each recursor the program uses is given
compiled code of its own, by cases and recursion, and a `@[csimp]` lemma that has the compiler use
it in place of the recursor. The kernel never sees that code: it checks the answer's terms as
before. Adapted from Mathlib's `Mathlib/Util/CompileInductive.lean` (Apache 2.0; Parth Shastri,
Gabriel Ebner, Mario Carneiro).

What isn't compiled is still checked and still computes in the kernel (`decide +kernel`), and is
reported with a warning.
-/
module

public meta import Lean

public meta section

open Lean Meta

namespace Cronch

/-- Whether `n` has a `@[csimp]` lemma, which the compiler uses in its place. -/
def hasCSimp (env : Environment) (n : Name) : Bool :=
  (Compiler.CSimp.ext.getState env).map.contains n

/-- A name under `under` for the code of `n`, or for its lemma: inside a declaration, Lean adds
only constants under its name. -/
def implName (under n : Name) (what : String) : Name :=
  under ++ n.str what

/-- Registers `impl` as the compiled code of `n`, of the same type, by a `@[csimp]` lemma
`n = impl`. The lemma is not proved: as Mathlib's, it is a `partial` constant defined as itself,
which only the compiler reads. -/
def useAsCode (under n impl : Name) (levelParams : List Name) : MetaM Unit := do
  let levels := levelParams.map Level.param
  let eq := implName under n "cronch_eq"
  addDecl <| .mutualDefnDecl [{
    name := eq, levelParams, type := ← mkEq (.const n levels) (.const impl levels)
    value := .const eq levels, hints := .opaque, safety := .partial }]
  Compiler.CSimp.add eq .global

/-- Compiles the definition `dv`: in place if this file made it, else as a copy, used as its code. -/
def compileDefn (under : Name) (dv : DefinitionVal) : MetaM Unit := do
  if hasCSimp (← getEnv) dv.name then return
  if ((← getEnv).getModuleIdxFor? dv.name).isNone then
    return ← compileDecl (.defnDecl dv)
  let impl := implName under dv.name "cronch_impl"
  addAndCompile (.defnDecl { dv with name := impl })
  useAsCode under dv.name impl dv.levelParams

/-- Compiled code for the recursor `rv` of the inductive `iv` and those defined with it: by cases on
the major premise, each case calling the code of the recursor for the recursive fields. Mathlib's
`compileInductiveOnly`, without its warnings. -/
def compileRecursor (under : Name) (iv : InductiveVal) (rv : RecursorVal) : MetaM Unit := do
  if ← isProp rv.type then return
  let replace (repl : List (Name × Name)) (e : Expr) : Expr :=
    e.replace fun | .const n us => (repl.lookup n).map (.const · us) | _ => none
  -- A structure that isn't recursive: the case of its one constructor, on its fields.
  if !iv.isRec && rv.numMotives == 1 && iv.numCtors == 1 && iv.numIndices == 0 then
    let value ← forallTelescope rv.type fun xs _ => do
      let fields := (List.range rv.rules[0]!.nfields).toArray.map (xs[rv.getMajorIdx]!.proj iv.name)
      mkLambdaFVars xs (mkAppN xs[rv.getFirstMinorIdx]! fields)
    let impl := implName under rv.name "cronch_impl"
    addAndCompile (.defnDecl { rv with name := impl, value, hints := .abbrev, safety := .safe })
    useAsCode under rv.name impl rv.levelParams
    return
  let rvs ← if rv.numMotives == 1 then pure [rv] else
    let names := if rv.numMotives ≤ iv.all.length then iv.all.map mkRecName
      else iv.all.map mkRecName ++
        (List.range (rv.numMotives - iv.all.length)).map fun i => iv.all[0]!.str s!"rec_{i+1}"
    names.mapM getConstInfoRec
  let repl := rvs.map fun r => (r.name, implName under r.name "cronch_impl")
  let decls ← rvs.mapM fun r => do
    let value ← forallTelescope r.type fun xs body => do
      let major := xs[r.getMajorIdx]!
      (← whnfD (← inferType major)).withApp fun head args => do
        let .const ind levels' := head | throwError "cronch: {r.name}'s major premise isn't of an inductive"
        let ind ← getConstInfoInduct ind
        let r' ← getConstInfoRec (mkRecName ind.name)
        if !ind.isRec && r'.numMotives == 1 && ind.numCtors == 1 && ind.numIndices == 0 then
          let rule := r.rules[0]!
          let v := Expr.beta (replace repl rule.rhs) xs[:r.getFirstIndexIdx]
          let v := v.beta ((List.range rule.nfields).toArray.map (major.proj ind.name))
          mkLambdaFVars xs v
        else
          let v := Expr.const (mkCasesOnName ind.name) (.param r.levelParams.head! :: levels')
          let v := mkAppN v args[:r'.numParams]
          let v := .app v (← mkLambdaFVars xs[r.getFirstIndexIdx:] body)
          let v := mkAppN v xs[r.getFirstIndexIdx:]
          let v := mkAppN v <| r.rules.toArray.map fun rule =>
            Expr.beta (replace repl rule.rhs) xs[:r.getFirstIndexIdx]
          mkLambdaFVars xs v
    return { r with name := (repl.lookup r.name).get!, value, hints := .opaque, safety := .partial :
      DefinitionVal }
  addAndCompile (.mutualDefnDecl decls)
  for r in rvs do
    useAsCode under r.name (repl.lookup r.name).get! r.levelParams

/-- Compiles the recursor of the inductive `ind` (unless it has code, as `Nat.rec` has), then the
definitions made with it that programs use: `recOn`, `brecOn` and its `go`. -/
def compileInductive (under : Name) (ind : Name) : MetaM Unit := do
  let iv ← getConstInfoInduct ind
  let rv ← getConstInfoRec (mkRecName iv.name)
  unless hasCSimp (← getEnv) rv.name do compileRecursor under iv rv
  for n in iv.all do
    for aux in [mkRecOnName n, (mkBRecOnName n).str "go", mkBRecOnName n] do
      if let some (.defnInfo dv) := (← getEnv).find? aux then compileDefn under dv

/-- The inductive whose recursion `n` is: `T` for `T.rec`, `T.recOn`, `T.brecOn`, `T.brecOn.go`
and `T.below`. -/
def recursionOf (env : Environment) (n : Name) : Option Name :=
  let ind := match n with
    | .str (.str t "brecOn") "go" => t
    | .str t "rec" | .str t "recOn" | .str t "brecOn" | .str t "below" => t
    | .str t s => if s.startsWith "rec_" then t else .anonymous
    | _ => .anonymous
  if ind matches .anonymous then none else
  match env.find? ind with | some (.inductInfo _) => some ind | _ => none

/-- Compiles the definition `d`, an answer's program, so that it runs: if Lean's compiler can't,
after the recursors its code uses, wherever they come from (`Compile.lean`'s header), each once.
Not tried first: a definition that fails to compile is marked `noncomputable`. `under` is where
code of the file's imports goes. What still won't compile is reported, not an error: the answer is
checked either way. -/
def compileProgram (under : Name) (d : Declaration) : MetaM Unit := do
  -- The recursions its value uses, through definitions that have no code yet.
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut inds : Array Name := #[]
  let mut todo := d.getNames.foldl (init := []) fun t n =>
    match env.find? n with | some c => c.getUsedConstantsAsSet.toList ++ t | none => t
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ind := recursionOf env n then
      unless inds.contains ind do inds := inds.push ind
    else if let some (.defnInfo dv) := env.find? n then
      -- One of the answer's own definitions, such as a `match_1`, not one of an import, which
      -- has its own code.
      if (env.getModuleIdxFor? n).isNone then todo := dv.value.getUsedConstants.toList ++ todo
  for ind in inds do
    try compileInductive under ind
    catch e => logWarning m!"cronch: {ind}'s recursor not compiled: {e.toMessageData}"
  try compileDecl d
  catch e => logWarning m!"cronch: {d.getNames} not compiled, so not run: {e.toMessageData}"

end Cronch
