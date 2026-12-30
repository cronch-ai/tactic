import Cronch

-- No node and no answer kept: `grind` closes this goal on this machine, and the tactic keeps its
-- proof as the goal's answer.
theorem append_nil_length (xs : List Nat) : (xs ++ []).length = xs.length := by cronch

-- The goal keeps its hypothesis, `∀ p q : Prop, q → p`, which doesn't prove it: no tactic does,
-- so it stays open.
theorem not_from_hypotheses (p q : Prop) (hq : q) : p ∨ q := by
  apply Or.inl
  cronch
