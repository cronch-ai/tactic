-- What the test node holds: protocol vectors/lean4/Holes.lean's `two_mul_step`, whose goal is the
-- hole of tests/Holes.lean, and everything it uses, from Lean's core.
theorem two_mul_step : ∀ n : Nat, n + n = 2 * n := fun n => (Nat.two_mul n).symm
