def twice (n : Nat) : Nat := n + n

theorem twice_add_zero : ∀ n : Nat, twice n + 0 = n + n := by intro n; rw [twice, Nat.add_zero]
