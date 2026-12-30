import Cronch
/-! Two structures of one type, and a theorem of each with one shape: `Cronch/Local.lean` must tell
them apart by their constructors, as with Mathlib's `Monoid.one_mul` and `one_mul`. And two that
differ only by name, as `Neg` and `Inv` do: an answer keeps the names of structures. -/
open Lean Meta Cronch

class Small (α : Type) where
  one : α
class Big (α : Type) where
  one : α
  two : α
theorem small_one (α : Type) [Small α] (a : α) (h : a = Small.one) : Small.one = a := h.symm
theorem big_one (α : Type) [Big α] (a : α) (h : a = Big.one) : Big.one = a := h.symm

class Flip (α : Type) where
  act : α → α
class Turn (α : Type) where
  act : α → α
/-! Two definitions alike, and a definition and a theorem of each, as of `WithBot` and `WithTop`:
translation makes one constant of each two, so either theorem will do for a statement that mixes
the names. -/
def Low (α : Type) := Option α
def High (α : Type) := Option α
def Low.some {α : Type} (a : α) : Low α := Option.some a
def High.some {α : Type} (a : α) : High α := Option.some a
theorem low_ne (α : Type) (a b : α) (h : a ≠ b) : Low.some a ≠ Low.some b :=
  fun k => h (Option.some.inj k)
def mixed : Prop := ∀ (α : Type) (a b : α) (_ : a ≠ b), High.some a ≠ (Low.some b : Low α)

theorem flip_twice (α : Type) [Flip α] (a : α) (h : Flip.act a = a) : Flip.act (Flip.act a) = a := by
  rw [h, h]
theorem turn_twice (α : Type) [Turn α] (a : α) (h : Turn.act a = a) : Turn.act (Turn.act a) = a := by
  rw [h, h]
/-! Two theorems whose statements differ only in the order of their universes, as those of
`Option.map₂_comm` and its `_proof_1_1` do. -/
theorem pair_uv.{u, v} (α : Type u) (β : Type v) (p : α × β) : p.2 = p.2 ∧ p.1 = p.1 := ⟨rfl, rfl⟩
theorem pair_vu.{v, u} (α : Type u) (β : Type v) (p : α × β) : p.2 = p.2 ∧ p.1 = p.1 := ⟨rfl, rfl⟩

/-- The theorem of the file found for the statement of `thm` (its value, if it is a `Prop`), when an answer names all of
`own` as composition does: a structure and its constructor `<CID>.<name>`, a definition `<CID>`. -/
def foundFor (thm : Name) (own : List Name) : MetaM (Option Name) := do
  let env ← getEnv
  let answers (n : Name) : Name := if !own.contains n then n else match env.find? n with
    | some (.defnInfo _) => .mkSimple s!"bafyrei{n}"
    | _ => .mkSimple "bafyreistructure" ++ n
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
  let says := if c.type.isProp then c.value! else c.type
  let goal := .axiomInfo
    { name := `goal, levelParams := c.levelParams, type := renameExpr answers says, isUnsafe := false }
  let found ← findLocal { constMap := consts.insert `goal goal, constOrder := #[] } {} #[`goal]
  return found[`goal]?

#eval show MetaM Unit from do
  logInfo m!"small: {← foundFor ``small_one [``Small, ``Small.mk, ``Small.one]}"
  logInfo m!"big: {← foundFor ``big_one [``Big, ``Big.mk, ``Big.one]}"
  logInfo m!"flip: {← foundFor ``flip_twice [``Flip, ``Flip.mk, ``Flip.act]}"
  logInfo m!"turn: {← foundFor ``turn_twice [``Turn, ``Turn.mk, ``Turn.act]}"
  logInfo m!"uv: {← foundFor ``pair_uv []}"
  logInfo m!"vu: {← foundFor ``pair_vu []}"
  logInfo m!"mixed: {← foundFor ``mixed []}"
  -- Names as `dir/local` keeps them, one of them with macro scopes.
  let names := [`a.b, `a.«b c», .num `a 3, .str .anonymous "3", addMacroScope `Some.Module `wrapped._proof_1 2]
  logInfo m!"names read back: {names.all fun n => readName (nameJson n) == n}, {readName "Nat.add_comm"}"
