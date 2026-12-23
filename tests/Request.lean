import Cronch

def double (n : Nat) : Nat := n + n

-- No one has answered it: put to others as a bounty of 10 dollars.
theorem by_bounty (n : Nat) : double n = 2 * n := by cronch bounty 10 post

-- `two_mul_step`'s goal, as a private task.
set_option cronch.unit "budget/v1:calls" in
theorem by_task (n : Nat) : n + n = 2 * n := by cronch task 1 600 post

-- Written, not sent yet.
theorem not_sent (n : Nat) : double n = n + n := by cronch bounty 2.5
