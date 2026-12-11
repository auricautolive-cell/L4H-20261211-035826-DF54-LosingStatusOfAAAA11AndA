import Mathlib

-- CRIM (note.tex, Section 1): a position is a partition, encoded as a list of
-- positive parts in nonincreasing order. A move deletes one row (a part) or one
-- column of the Young diagram and joins the remaining pieces.

-- Deletion of column `j` (1-indexed): every row of length at least `j` loses
-- one cell; rows that become empty are discarded.
def crimColDel (l : List ℕ) (j : ℕ) : List ℕ :=
  (l.map fun x => if j ≤ x then x - 1 else x).filter (fun x => x ≠ 0)

-- All followers: delete any row, or delete any column `1 ≤ j ≤ λ₁`.
def crimFollowers (l : List ℕ) : List (List ℕ) :=
  ((List.range l.length).map fun i => l.eraseIdx i) ++
  ((List.range' 1 (l.foldr max 0)).map fun j => crimColDel l j)

-- Normal-play losing positions; fuel `l.sum` (number of cells) suffices since
-- every move removes at least one cell.
def crimLosingAux : ℕ → List ℕ → Prop
  | 0, _ => True
  | n + 1, l => ∀ m ∈ crimFollowers l, ¬ crimLosingAux n m

def crimLosing (l : List ℕ) : Prop := crimLosingAux l.sum l

-- Corollary 5 (core statement): for every a ≥ 1, [a,a,a] and [a,1,1] are
-- losing exactly when a > 1 is odd, and [a] is always winning.
def wishpool_target_prop : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    (crimLosing [a, a, a] ↔ (1 < a ∧ Odd a)) ∧
    (crimLosing [a, 1, 1] ↔ (1 < a ∧ Odd a)) ∧
    ¬ crimLosing [a]
