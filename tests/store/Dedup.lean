import Lean

-- A tool a search found elsewhere: dedup, a new recursive function, with its proof. A node holds it;
-- tests/data/Wish.lean asks for its goal by type alone. The goal is a type of data, which Lean takes
-- as a theorem only unchecked, as `by cronch` names it (`Cronch.exportSpec`), so `data_theorem`
-- states it the same way, for translation to make the goal and its construction.
open Lean Elab Command in
elab "data_theorem " n:ident " : " t:term " := " v:term : command => liftTermElabM do
  let type ← instantiateMVars (← Term.elabType t)
  let value ← Term.elabTermEnsuringType v type
  Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := n.getId, levelParams := [], type, value })
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem dedup_mem : ∀ l x, x ∈ dedup l ↔ x ∈ l
  | [], _ => by simp [dedup]
  | y :: ys, x => by
    unfold dedup
    have := dedup_mem ys x
    split <;> simp_all <;> grind

theorem dedup_nodup : ∀ l, (dedup l).Nodup
  | [] => by simp [dedup]
  | y :: ys => by
    unfold dedup
    have := dedup_nodup ys
    split
    · exact this
    · simp_all [dedup_mem]

data_theorem myDedup : { f : List Nat → List Nat // ∀ l, (f l).Nodup ∧ ∀ x, x ∈ f l ↔ x ∈ l } :=
  ⟨dedup, fun l => ⟨dedup_nodup l, dedup_mem l⟩⟩

-- A second tool, recursive on lists too: its code uses the recursor code the first one made.
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_eq : ∀ l, total l = l.foldr (· + ·) 0
  | [] => rfl
  | x :: xs => by simp [total, total_eq xs]

data_theorem mySum : { f : List Nat → Nat // ∀ l, f l = l.foldr (· + ·) 0 } :=
  ⟨total, total_eq⟩

-- A third, recursive on `Nat`, whose recursor has code in core already: only what is made with
-- it (`Nat.brecOn`) gets code.
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => n + 1 + tri n

theorem tri_eq : ∀ n, 2 * tri n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by have := tri_eq n; simp only [tri]; grind

data_theorem myTri : { f : Nat → Nat // ∀ n, 2 * f n = n * (n + 1) } := ⟨tri, tri_eq⟩
