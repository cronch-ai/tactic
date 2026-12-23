import Cronch

-- protocol vectors/lean4/Holes.lean's `double_even_split`, with `by cronch` for its `sorry`. Its
-- hole is the goal of `two_mul_step` there, in the protocol's vectors:
-- expect: bafyreidyyef4jyrsz4z6vup7fgtoknyukcxeyvq2jiym7jz4e4my25bo6q
def double (n : Nat) : Nat := n + n

theorem double_even_split (n : Nat) : double n % 2 = 0 := by
  have h : n + n = 2 * n := by cronch
  show (n + n) % 2 = 0
  rw [h]
  exact Nat.mul_mod_right 2 n
