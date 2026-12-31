import Cronch

structure Interval where
  lo : Nat
  hi : Nat

instance : Membership Nat Interval := ⟨fun i n => i.lo ≤ n ∧ n < i.hi⟩

-- True by definition, but only once the file's own instance is unfolded: `rfl` does, and `grind`,
-- `simp`, `omega` and `decide` don't.
theorem mem_iff (i : Interval) (n : Nat) : n ∈ i ↔ i.lo ≤ n ∧ n < i.hi := by cronch
