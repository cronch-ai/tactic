import Cronch

-- Tools by wishing, asked for by type alone. The node's answers are new recursive functions, in
-- kernel form: the recursors their code uses are compiled, so they run.
def myDedup : { f : List Nat → List Nat // ∀ l, (f l).Nodup ∧ ∀ x, x ∈ f l ↔ x ∈ l } := by cronch

def mySum : { f : List Nat → Nat // ∀ l, f l = l.foldr (· + ·) 0 } := by cronch

def myTri : { f : Nat → Nat // ∀ n, 2 * f n = n * (n + 1) } := by cronch

#eval myDedup.val [3, 1, 3, 2, 1]
#eval mySum.val [3, 1, 3, 2, 1]
#eval (myDedup.val ((List.range 3000).map (· % 100))).length
#eval mySum.val (List.range 100000)
#eval myTri.val 1000
