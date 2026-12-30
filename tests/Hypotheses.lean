import Cronch

-- The goal keeps the hypotheses its conclusion doesn't mention. Without `hp` the hole would be
-- `∀ p q : Prop, p`, which is false; with it, `∀ p q : Prop, p → q → p`, which `grind` proves.
theorem from_hypothesis (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · cronch
  · exact hq

-- A variable and hypotheses the conclusion doesn't mention: without `b`, `h₁` and `h₂` the hole
-- would be `∀ a c : Nat, a ≤ c`.
theorem through_middle (a b c : Nat) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  cronch

-- A `let` keeps its value: `∀ m : Nat, m = 5` would be false.
theorem let_value : True := by
  let m := 5
  have k : m = 5 := by cronch
  trivial
