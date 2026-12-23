import Cronch

-- protocol vectors/lean4/Holes.lean's `double_even`, with `by cronch` for its `sorry`. Its goal
-- links `double`, a definition of this file that no node has read, so asking a node about it
-- sends `double` along with the goal.
-- expect: bafyreiabw6pjxkuphjvnewqzvfh2s7ugx37suo4beg4rmiozhdetrskb6q
def double (n : Nat) : Nat := n + n

theorem double_even (n : Nat) : double n % 2 = 0 := by cronch
