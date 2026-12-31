module

public import Cronch

public section

-- A `module` file sees only what its imports export: Lean's theorems with no proofs. Its goals are
-- still the ones a fill of the file makes.
def double (n : Nat) : Nat := n + n

theorem double_two_mul (n : Nat) : double n = 2 * n := by cronch

theorem add_zero' (n : Nat) : n + 0 = n := by cronch

-- Types of the file, whose constructors use them back.
structure Point where
  x : Nat

theorem point_add_zero (p : Point) : p.x + 0 = p.x := by cronch

mutual
inductive Even' where
  | zero
  | succ (n : Odd')
inductive Odd' where
  | succ (n : Even')
end

theorem even_or (a b : Even') : a = b ∨ (a = b → False) := by cronch
