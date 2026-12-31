import Cronch

-- The same goal, asked for by its type alone: `cronch` closes it with the kept program, which the
-- kernel checks. `noncomputable` until an answer's programs are compiled, so they run.
noncomputable def isqrt : { f : Nat → Nat // ∀ n, f n * f n ≤ n ∧ n < (f n + 1) * (f n + 1) } :=
  by cronch

-- It computes: the kernel evaluates it.
example : isqrt.val 99 = 9 := by decide +kernel
