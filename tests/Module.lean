module

public import Cronch

public section

-- A `module` file sees only what its imports export: Lean's theorems with no proofs. Its goals are
-- still the ones a fill of the file makes.
def double (n : Nat) : Nat := n + n

theorem double_two_mul (n : Nat) : double n = 2 * n := by cronch

theorem add_zero' (n : Nat) : n + 0 = n := by cronch
