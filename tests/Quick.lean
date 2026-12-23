import Cronch

-- No node and no answer kept: `grind` closes this goal on this machine, and the tactic keeps its
-- proof as the goal's answer.
theorem append_nil_length (xs : List Nat) : (xs ++ []).length = xs.length := by cronch

-- The goal is closed over `p` and `q` only, `∀ p q : Prop, p`, since the hole uses no `hp`:
-- no tactic proves it, so it stays open.
theorem not_from_hypotheses (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · cronch
  · exact hq
