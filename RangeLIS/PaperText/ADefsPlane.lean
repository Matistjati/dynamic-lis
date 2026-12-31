import Mathlib

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Points, vertices, chains (Section 3 of paper 1, Appendix C of paper 1)

A point and a vertex are pairs (position, key) of integers. `u ≤ v` is the order of Mathlib on pairs, that
is, `≤` in both coordinates (`plane_le_iff`).

* `u ≪ v`              the text writes `u < v`: strictly smaller *in both* coordinates
* `PointSet P`         at most one point in every position and for every key
* `IsChainOf S s`      `s = c¹ ≪ c² ≪ ⋯` is a chain of points of `S`
* `lenOf S`            the *length* of a set of points: the length of its longest chain
* `ch P u v`           longest chain between two vertices, with the negative values if not `u ≤ v`
* `STree`, `anc`       a binary search tree over positions; the nodes on the path from the root to `j`
-/

namespace RangeLIS.PaperText

/-- A pair (position, key): a point or a vertex. -/
abbrev Pt := ℤ × ℤ

theorem plane_le_iff (u v : Pt) : u ≤ v ↔ u.1 ≤ v.1 ∧ u.2 ≤ v.2 := Prod.le_def

/-- "we write `u < v` if it holds strictly *in both* coordinates" (Mathlib's `<` on pairs is another
relation, so there is a new sign). -/
def SLt (u v : Pt) : Prop := u.1 < v.1 ∧ u.2 < v.2

@[inherit_doc] infix:50 " ≪ " => SLt

/-- "The set of points always has at most one point in every position and for every key." -/
structure PointSet (P : Finset Pt) : Prop where
  /-- one point per position -/
  pos : ∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 → c = c'
  /-- one point per key -/
  key : ∀ c ∈ P, ∀ c' ∈ P, c.2 = c'.2 → c = c'

/-- "A *chain* is a sequence of points `c¹ < c² < ⋯`", here of points of `S`. -/
structure IsChainOf (S : Set Pt) (s : List Pt) : Prop where
  /-- points of the set -/
  mem : ∀ c ∈ s, c ∈ S
  /-- increasing in both coordinates -/
  inc : s.Pairwise SLt

/-- "the *length* of a set of points is the length of its longest chain" -/
noncomputable def lenOf (S : Set Pt) : ℕ := sSup {m | ∃ s, IsChainOf S s ∧ s.length = m}

/-- `ch(u, v)` is "the length of `{c ∈ P : u < c ≤ v}`" for `u ≤ v`. "If `u ≰ v`, we set
`ch(u, v) = -max(0, u₁ - v₁) - max(0, u₂ - v₂)`." -/
noncomputable def ch (P : Finset Pt) (u v : Pt) : ℤ :=
  open Classical in
  if u ≤ v then (lenOf {c | c ∈ P ∧ u ≪ c ∧ c ≤ v} : ℤ)
  else -max 0 (u.1 - v.1) - max 0 (u.2 - v.2)

/-- A binary tree with positions at its nodes. -/
inductive STree where
  /-- the empty tree -/
  | nil : STree
  /-- left subtree, position of the root, right subtree -/
  | node : STree → ℤ → STree → STree

/-- The positions in the tree. -/
def STree.Mem (j : ℤ) : STree → Prop
  | .nil => False
  | .node l a r => l.Mem j ∨ j = a ∨ r.Mem j

/-- A search tree: smaller positions to the left, larger ones to the right. -/
def STree.IsSearch : STree → Prop
  | .nil => True
  | .node l a r => (∀ j, l.Mem j → j < a) ∧ (∀ j, r.Mem j → a < j) ∧ l.IsSearch ∧ r.IsSearch

/-- "Let `anc(j)` be the set of the nodes on the path from the root to `j`, with `j` itself." -/
def STree.anc : STree → ℤ → List ℤ
  | .nil, _ => []
  | .node l a r, j => a :: if j < a then l.anc j else if a < j then r.anc j else []

end RangeLIS.PaperText
