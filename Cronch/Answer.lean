/-
The answer to a goal: asked of a node, kept in `.cronch/answers/<goal>`, and checked by Lean's
kernel in the file's own environment before it closes anything.
-/
import Lean
import LeanExport.Parse
import Cronch.Goal

open Lean Meta

namespace Cronch

register_option cronch.ask : Bool := {
  defValue := true
  descr := "Whether `cronch` may ask a node about a goal, which tells the node the goal"
}

register_option cronch.pull : Bool := {
  defValue := false
  descr := "Whether `cronch` asks the node outside the editor too. A build doesn't: it reads only \
    `cronch.answers`"
}

register_option cronch.node : String := {
  defValue := "https://node.cronch.org/"
  descr := "The node `cronch` asks"
}

register_option cronch.answers : String := {
  defValue := ".cronch/answers"
  descr := "The directory of answers, one directory per goal, named by its CID"
}

register_option cronch.helper : String := {
  defValue := "cronch"
  descr := "This package's `cronch` binary (helper/), by path or by name on PATH"
}

register_option cronch.compose : String := {
  defValue := "cronch-compose"
  descr := "The protocol's `cronch-compose` binary, by path or by name on PATH"
}

/-- Whether this run of the tactic may ask the node: in the editor, or with `cronch.pull`. -/
def mayAsk : CoreM Bool := do
  let o ← getOptions
  return cronch.ask.get o && (cronch.pull.get o || Elab.inServer.get o)

/-- Asks the node for `goal`'s answer, written to `dir` if it has one; `objects` are the goal's
own, which the helper doesn't fetch or write. Whether there's an answer now. -/
def ask (goal : String) (objects dir : System.FilePath) : CoreM Bool := do
  let o ← getOptions
  let node := cronch.node.get o
  if let some parent := dir.parent then IO.FS.createDirAll parent
  let out ← IO.Process.output {
    cmd := cronch.helper.get o
    args := #["answer", node, goal, objects.toString, dir.toString] }
  if out.exitCode != 0 then
    logWarning m!"cronch: couldn't ask {node}: {out.stderr}"
    return false
  return out.stdout.startsWith "answered "

/-- The name composition gives the constant at `position` of the inductive `h`, whose types are
`types` (protocol `cronch-compose`, `member_suffix`): `<h>.<type>`, `<h>.<type>.<ctor>`,
`<h>.<type>.rec`, then `<h>.0.rec_<i>`. -/
def memberName (h : Name) (types : List Nat) (position : Nat) : Name := Id.run do
  let n := types.length
  if position < n then return h.num position
  let mut i := position - n
  for (count, t) in types.zipIdx do
    if i < count then return (h.num t).num i
    i := i - count
  if i < n then (h.num i).str "rec" else (h.num 0).str s!"rec_{i - n + 1}"

/-- The constants of the goal's translation, by the names composition gives them: a definition
`<h>`, a member of an inductive by `memberName`, a theorem by its construction `<c>.<g>` and, where
it is cited, by its goal `<g>`.

Translation keeps no names, so constants that differ only by names have one CID: `HAdd` and `HMul`
are one inductive, and `instHAdd` and `instHMul` one definition. Such a CID is left out: it
names no one constant of the file. `placement` decides which of the rest are the file's. -/
def fileNames (summary : Json) : CoreM (Std.HashMap Name Name) := do
  let env ← getEnv
  let some (refs : Std.TreeMap.Raw String Json) := (summary.getObjValD "refs").getObj?.toOption
    | throwError "cronch: the translator's summary has no refs"
  let refs := refs.toList.map fun (n, r) => (n.toName, r)
  -- Each inductive's types, as counts of their constructors, by its object.
  let mut types : Std.HashMap String (List Nat) := {}
  for (n, r) in refs do
    if let .arr #[.str "member", .str h, _] := r then
      if let some (.inductInfo v) := env.find? n then
        types := types.insert h <| v.all.map fun t =>
          match env.find? t with | some (.inductInfo w) => w.ctors.length | _ => 0
  -- Every file name of each composed name.
  let mut names : Std.HashMap Name (List Name) := {}
  for (n, r) in refs do
    let keys := match r with
      | .arr #[.str "def", .str h] => [Name.mkSimple h]
      | .arr #[.str "member", .str h, .num i] =>
        (types[h]?.map fun ts => memberName (Name.mkSimple h) ts i.mantissa.toNat).toList
      | .arr #[.str "value", .str c, .str g] =>
        if n == `_cronch_goal then [] else [(Name.mkSimple c).str g, Name.mkSimple g]
      | _ => []
    for k in keys do
      names := names.alter k fun ns => some (n :: ns.getD [])
  return names.fold (init := {}) fun m k ns =>
    match ns.eraseDups with | [n] => if env.contains n then m.insert k n else m | _ => m

partial def renameExpr (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (f n) us)
    | .proj s i x => some (.proj (f s) i (renameExpr f x))
    | _ => none

/-- `e` with every binder named `x` and explicit, and no annotations (`@&`): translation keeps
none of them. -/
partial def eraseBinders (e : Expr) : Expr :=
  e.replace fun
    | .forallE _ t b _ => some (.forallE `x (eraseBinders t) (eraseBinders b) .default)
    | .lam _ t b _ => some (.lam `x (eraseBinders t) (eraseBinders b) .default)
    | .mdata _ b => some (eraseBinders b)
    | _ => none

/-- Where each constant of `exported` goes: at the file's constant `names` gives it, or its own
name if the file has one of that name (a built-in), where that constant has the same type (and
constructors' types) once renamed; otherwise under `under`, to be added and checked. A constant
used where the file's is skipped needs no check: everything that uses it is checked against the
file's. Same names and another type make another constant: `LT.lt`'s type names `LT`, which
translation can't tell from `LE`, so an answer's `LT.lt` whose `LT` goes under `under` goes there
too. A constructor or recursor goes where its inductive goes. -/
def placement (exported : LeanExport.ExportedEnv) (names : Std.HashMap Name Name)
    (under : Name) : CoreM (Name → Name) := do
  let env ← getEnv
  let owner (n : Name) : Name := match exported.constMap[n]? with
    | some (.ctorInfo v) => v.induct
    | some (.recInfo v) => v.all.headD n
    | _ => n
  let file (n : Name) : Option Name :=
    match names[n]? with
    | some m => some m
    | none => if env.contains n then some n else none
  let place (kept : NameSet) (n : Name) : Name :=
    if kept.contains (owner n) then (file n).getD (under ++ n) else under ++ n
  let mut kept : NameSet := {}
  for n in exported.constOrder do
    let some c := exported.constMap[n]? | continue
    if c matches .ctorInfo _ | .recInfo _ then continue
    let members := match c with | .inductInfo v => v.all | _ => [n]
    let tried := members.foldl (·.insert ·) kept
    let same (m : Name) : Bool := match exported.constMap[m]?, (file m).bind env.find? with
      | some a, some b => a.levelParams.length == b.levelParams.length &&
          eraseBinders ((renameExpr (place tried) a.type).instantiateLevelParams a.levelParams
            (b.levelParams.map mkLevelParam)) == eraseBinders b.type
      | _, _ => false
    let ctors (m : Name) : List Name := match exported.constMap[m]? with
      | some (.inductInfo v) => v.ctors | _ => []
    if members.all fun m => same m && (ctors m).all same then kept := tried
  return place kept

/-- Adds the declarations of `exported` to the environment, each named by `f`, in their order,
skipping those the environment has. The kernel checks each; an axiom the environment lacks is
refused, so an answer can prove nothing by assuming it. Constructors and recursors are the
kernel's own, made with their inductive. -/
def addExported (exported : LeanExport.ExportedEnv) (f : Name → Name) : CoreM Unit := do
  let ty (c : ConstantInfo) := renameExpr f c.type
  for n in exported.constOrder do
    if (← getEnv).contains (f n) then continue
    let some c := exported.constMap[n]? | continue
    match c with
    | .defnInfo v => addDecl <| .defnDecl { v with
        name := f n, type := ty c, value := renameExpr f v.value, all := v.all.map f }
    | .thmInfo v => addDecl <| .thmDecl { v with
        name := f n, type := ty c, value := renameExpr f v.value, all := v.all.map f }
    | .opaqueInfo v => addDecl <| .opaqueDecl { v with
        name := f n, type := ty c, value := renameExpr f v.value, all := v.all.map f }
    | .inductInfo v =>
      let types ← v.all.mapM fun t => do
        let some (ConstantInfo.inductInfo w) := exported.constMap[t]?
          | throwError "cronch: the answer's export lacks {t}"
        let ctors ← w.ctors.mapM fun k => do
          let some k' := exported.constMap[k]? | throwError "cronch: the answer's export lacks {k}"
          pure { name := f k, type := ty k' : Constructor }
        pure { name := f t, type := renameExpr f w.type, ctors : InductiveType }
      addDecl <| .inductDecl v.levelParams v.numParams types v.isUnsafe
    | .ctorInfo _ | .recInfo _ => pure ()
    | .axiomInfo _ | .quotInfo _ =>
      throwError "cronch: the answer rests on {f n}, an axiom this file doesn't have"

/-- Checks the answer in `dir` to the goal whose translation is `summary` and `objects`, and adds
it to the environment: each `(construction, goal)` of `dir/pairs` composed by `cronch-compose`
into Lean declarations, renamed to the file's own constants where the translation names them,
the others placed under `cronch` (and the declaration being elaborated), and added for the kernel
to check. A cited goal is the theorem of its own pair, which comes
before. The constant that proves the goal, and the construction's CID. -/
def addAnswer (dir objects : System.FilePath) (summary : Json) : CoreM (Name × String) := do
  let compose := cronch.compose.get (← getOptions)
  IO.FS.withTempDir fun tmp => do
    let all := tmp / "objects"
    IO.FS.createDirAll all
    for d in [objects, dir] do
      for e in ← d.readDir do
        if e.fileName != "pairs" && e.fileName != "refs" then
          IO.FS.writeBinFile (all / e.fileName) (← IO.FS.readBinFile e.path)
    let language := (summary.getObjValD "language").getStr?.toOption.getD ""
    let out ← IO.Process.output {
      cmd := compose
      args := #[Lean.versionString, Lean.githash, language, all.toString,
        (dir / "pairs").toString, (tmp / "formed").toString] }
    if out.exitCode != 0 then
      throwError "cronch: {compose} failed: {out.stderr}"
    let pairs := (← IO.FS.readFile (dir / "pairs")).splitOn "\n" |>.filter (· ≠ "")
    let lines := out.stdout.splitOn "\n" |>.filter (· ≠ "")
    if pairs.isEmpty || lines.length != pairs.length then
      throwError "cronch: {compose} answered {lines.length} of {pairs.length} pairs in {dir}"
    -- A proof found here names the file's constants its translation has, which the goal's may not.
    let refs := dir / "refs"
    let summary ← if ← refs.pathExists then
        pure <| Json.mkObj [("refs", ← IO.ofExcept (Json.parse (← IO.FS.readFile refs)))]
      else pure summary
    let mut names ← fileNames summary
    -- Inside a declaration, Lean adds only constants under its name.
    let under := (← getEnv).asyncPrefix?.getD .anonymous ++ `cronch
    let mut last := (Name.anonymous, "")
    for (line, pair) in lines.zip pairs do
      let answer ← IO.ofExcept (Json.parse line)
      let [c, g] := pair.splitOn " " | throwError "cronch: {dir}/pairs: {pair}"
      let formed ← match answer.getObjValAs? String "formed" with
        | .ok formed => pure formed
        | .error _ => throwError "cronch: {dir}: composing {pair} refused: \
            {answer.getObjValD "refused"}"
      let exported ← IO.FS.withFile (tmp / "formed" / formed) .read fun h =>
        LeanExport.parseStream (.ofHandle h)
      let thm := (Name.mkSimple c).str g
      let place ← placement exported names under
      -- Checked now, so that nothing is said to be checked before the kernel has.
      withOptions (Elab.async.set · false) (addExported exported place)
      names := names.insert (Name.mkSimple g) (place thm)
      last := (place thm, c)
    return last

end Cronch
