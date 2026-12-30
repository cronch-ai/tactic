import Cronch
/-! Two structures of one type, and a theorem of each with one shape: `Cronch/Local.lean` must tell
them apart by their constructors, as with Mathlib's `Monoid.one_mul` and `one_mul`. -/
open Lean Meta Cronch

class Small (α : Type) where
  one : α
class Big (α : Type) where
  one : α
  two : α
theorem small_one (α : Type) [Small α] (a : α) (h : a = Small.one) : Small.one = a := h.symm
theorem big_one (α : Type) [Big α] (a : α) (h : a = Big.one) : Big.one = a := h.symm

/-- The theorem of the file found for the statement of `thm`, when an answer names all of
`own` in its own way. -/
def foundFor (thm : Name) (own : List Name) : MetaM (Option Name) := do
  let env ← getEnv
  let answers (n : Name) : Name := if own.contains n then `answer ++ n else n
  let some c := env.find? thm | throwError "no {thm}"
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for n in own do
    let some d := env.find? n | throwError "no {n}"
    consts := consts.insert (answers n) <| match d with
      | .defnInfo v => .defnInfo { v with
          type := renameExpr answers v.type, value := renameExpr answers v.value }
      | .inductInfo v => .inductInfo { v with ctors := v.ctors.map answers }
      | .ctorInfo v => .ctorInfo { v with type := renameExpr answers v.type }
      | d => d
  let goal := .axiomInfo
    { name := `goal, levelParams := c.levelParams, type := renameExpr answers c.type, isUnsafe := false }
  let found ← findLocal { constMap := consts.insert `goal goal, constOrder := #[] } {} #[`goal]
  return found[`goal]?

#eval show MetaM Unit from do
  logInfo m!"small: {← foundFor ``small_one [``Small, ``Small.mk, ``Small.one]}"
  logInfo m!"big: {← foundFor ``big_one [``Big, ``Big.mk, ``Big.one]}"
