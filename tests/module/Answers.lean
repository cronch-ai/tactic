module

public import Cronch

public section

-- A `module` file sees its imports' theorems as axioms: they are still its own lemmas.
theorem two_mul_self (n : Nat) : n + n = 2 * n := by cronch

-- The answer cites a theorem that Lean's library keeps private, so this file can't see it.
theorem cites_hidden (m n k : Nat) : (m : Int) + n + Int.ofNat k = m + (n + Int.ofNat k) := by
  cronch

#print axioms two_mul_self
#print axioms cites_hidden
