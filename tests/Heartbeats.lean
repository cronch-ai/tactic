import Cronch

-- What `cronch` does to name a goal isn't the proof's work: each `cronch` here would spend more
-- than this declaration's `maxHeartbeats`.
set_option maxHeartbeats 400 in
theorem two_goals (xs : List Nat) : (xs ++ []).length = xs.length ∧ [] ++ xs = xs := by
  have h1 : (xs ++ []).length = xs.length := by cronch
  have h2 : [] ++ xs = xs := by cronch
  exact ⟨h1, h2⟩
