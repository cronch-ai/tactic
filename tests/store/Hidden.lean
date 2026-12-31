import Lean

-- A proof that cites a private theorem of Lean's library, `Int.add_assoc.aux1`.
open Lean Elab Tactic in
elab "private_add_assoc" : tactic => do
  let aux := mkConst (mkPrivateNameCore `Init.Data.Int.Lemmas `Int.add_assoc.aux1)
  (← getMainGoal).assign <| .lam `m (mkConst ``Nat) (.lam `n (mkConst ``Nat) (.lam `k (mkConst ``Nat)
    (mkApp3 aux (.bvar 2) (.bvar 1) (mkApp (mkConst ``Int.ofNat) (.bvar 0))) .default) .default) .default

theorem cites_hidden : ∀ m n k : Nat, (m : Int) + n + Int.ofNat k = m + (n + Int.ofNat k) := by
  private_add_assoc
