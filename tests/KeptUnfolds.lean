import Cronch

-- A quick tactic's proof unfolds `twice` by `twice.eq_1`, which Lean makes while the proof runs: the
-- next build, which only reads the kept answer, doesn't have it.
def twice (n : Nat) : Nat := n + n

theorem twice_eq (n : Nat) : twice n = 2 * n := by cronch

#print axioms twice_eq
