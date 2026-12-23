import Cronch

-- Holes that close over some binders and not others, in tactic proofs.

-- Under `intro`: the hole is the whole statement.
theorem under_intro : ∀ n : Nat, n + 0 = n := by
  intro n
  cronch

-- Uses `b` and `a`, and `α` through their types; not `c` or `h`.
theorem some_binders.{u} {α : Sort u} (a b : α) (h : a = b) (c : Nat) : b = a := by
  have k : b = a := by cronch
  exact k

-- Two universes, the hole uses only the second.
theorem one_universe.{u, v} {α : Sort u} {β : Sort v} (x : α) (y : β) : y = y := by
  cronch

-- A `let`: closed over by its type.
theorem under_let (n : Nat) : n + 1 = n + 1 := by
  let m := n + 1
  have k : m = m := by cronch
  rfl

-- Two holes in one proof.
theorem two_holes (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · cronch
  · cronch

section
variable (k : Nat)
theorem section_variable : k * 1 = k := by cronch
end

-- Two universes, both used, in the declared order.
theorem two_universes.{v, u} {α : Sort u} {β : Sort v} (x : α) (y : β) : (x = x) ∧ (y = y) := by
  cronch

-- A universe Lean names itself (`u_1`).
theorem auto_universe {α : Type _} (x : α) (n : Nat) : x = x := by
  have k : x = x := by cronch
  exact k

-- A universe declared for the file.
universe w
theorem file_universe {α : Type w} (x : α) (n : Nat) : n = n ∧ x = x := by
  exact ⟨rfl, by cronch⟩
