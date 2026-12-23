import Cronch

-- Definitions of this file: no library has simp lemmas about them, so quick tactics unfold them.
def coeff (k : Nat) (j : Fin (k + 1)) : Nat := if j.val = k then 1 else 0

def step (x : Int) : Int := 2 * x + 1

theorem mul_self_mod (n : Nat) : n * n % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]

-- Closed by `grind [coeff]`.
theorem coeff_two : coeff 2 = fun j => if j.val < 2 then 0 else 1 := by cronch

-- Closed by `grind [step]`.
theorem step_sub (x : Int) : step x - step 0 = 2 * x := by cronch

-- The goal doesn't mention `mul_self_mod`, so only naming it helps: closed by
-- `grind [mul_self_mod]`.
theorem mul_self_add (n : Nat) : (n * n + n) % 2 = 0 := by cronch [mul_self_mod]

-- The same goal without the name: open.
theorem mul_self_add' (n : Nat) : (n * n + n) % 2 = 0 := by cronch
