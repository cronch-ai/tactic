import Cronch

-- protocol vectors/lean4/Holes.lean's `double_even_split`, with `by cronch` for its `sorry`. Its
-- hole is the goal of `two_mul_step` there, in the protocol's vectors:
-- expect: bafyreidepqrhfy4cm7jjxffgm7kwarni75z72uz3bkfu6xxpj5m3z2lj54
def double (n : Nat) : Nat := n + n

theorem double_even_split (n : Nat) : double n % 2 = 0 := by
  have h : n + n = 2 * n := by cronch
  show (n + n) % 2 = 0
  rw [h]
  exact Nat.mul_mod_right 2 n
