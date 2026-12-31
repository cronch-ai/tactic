import Cronch

-- The answer's proof is `rw [twice, Nat.add_zero]`, which cites `twice.eq_1`: Lean makes that
-- lemma when it is asked for.
def twice (n : Nat) : Nat := n + n

theorem twice_add_zero (n : Nat) : twice n + 0 = n + n := by cronch

#print axioms twice_add_zero
