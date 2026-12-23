import Cronch

-- `grind` proves this through `Lean.Grind.instOrderedRingInt`, whose statement cites
-- `Int.instIsLinearOrder`'s goal: one goal that `Lean.Grind.instIsLinearOrderInt` proves too. The
-- answer it keeps closes the goal again on the next build.
theorem fin_ite :
    (fun j : Fin 3 => if j.val = 2 then (1 : Nat) else 0) = fun j => if j.val < 2 then 0 else 1 := by
  cronch
