import Mathlib

/-!
# The definitions of Section 3 of paper 1 that Section 8 of paper 1 and Appendix B of paper 1 use

Section "Points and staircases" of the paper, written down literally.  A point and a vertex are both a pair of
integers `(position, key)`.  `u ≺ v` is the text's `u < v` (strictly in *both* coordinates); `u ≤ v` is Mathlib's
order of pairs, which is "in both coordinates", as in the text.
-/

namespace RangeLIS.PaperText.Legs

/-- A pair (position, key): a point `c = (c₁, c₂)` or a vertex `u = (u₁, u₂)`. -/
abbrev Pair := ℤ × ℤ

/-- "we write `u < v` if it holds strictly *in both* coordinates". -/
def Slt (u v : Pair) : Prop := u.1 < v.1 ∧ u.2 < v.2

@[inherit_doc] infix:50 " ≺ " => Slt

instance (u v : Pair) : Decidable (u ≺ v) := inferInstanceAs (Decidable (_ ∧ _))
instance (u v : Pair) : Decidable (u ≤ v) := inferInstanceAs (Decidable (_ ∧ _))

/-- A chain, as a set: any two different elements are comparable by `≺`. -/
def IsCh (C : Finset Pair) : Prop := ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → c ≺ c' ∨ c' ≺ c

instance (C : Finset Pair) : Decidable (IsCh C) := by unfold IsCh; infer_instance

/-- "the *length* of a set of points is the length of its longest chain". -/
def len (A : Finset Pair) : ℕ := (A.powerset.filter IsCh).sup Finset.card

/-- `ch(u,v)`: the length of `{c ∈ P : u < c ≤ v}` for `u ≤ v`, and
`-max(0,u₁-v₁) - max(0,u₂-v₂)` otherwise. -/
def ch (P : Finset Pair) (u v : Pair) : ℤ :=
  if u ≤ v then (len (P.filter fun c => u ≺ c ∧ c ≤ v) : ℤ)
  else -max 0 (u.1 - v.1) - max 0 (u.2 - v.2)

/-- "The set `P` of points always has at most one point in every position and for every key"; positions are
in `[1,M]` and keys in `[1,Y]`. -/
structure PointSet (M Y : ℕ) (P : Finset Pair) : Prop where
  pos : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ M
  key : ∀ c ∈ P, 1 ≤ c.2 ∧ c.2 ≤ Y
  injPos : ∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 → c = c'
  injKey : ∀ c ∈ P, ∀ c' ∈ P, c.2 = c'.2 → c = c'

/-- A vertex: `0 ≤ u₁ ≤ M` and `0 ≤ u₂ ≤ Y`. -/
def IsVertex (M Y : ℕ) (u : Pair) : Prop := 0 ≤ u.1 ∧ u.1 ≤ M ∧ 0 ≤ u.2 ∧ u.2 ≤ Y

/-- A staircase: vertices `Γ(0) = (M,0), …, Γ(M+Y) = (0,Y)`; every step goes one to the west or one to the
north.  (`Γ s` for `s > M+Y` has no meaning and is never used.) -/
structure Staircase (M Y : ℕ) where
  /-- the vertex with number `s` -/
  at_ : ℕ → Pair
  start : at_ 0 = ((M : ℤ), 0)
  stop : at_ (M + Y) = (0, (Y : ℤ))
  step : ∀ s < M + Y, at_ (s + 1) = ((at_ s).1 - 1, (at_ s).2) ∨ at_ (s + 1) = ((at_ s).1, (at_ s).2 + 1)

instance (M Y : ℕ) : CoeFun (Staircase M Y) fun _ => ℕ → Pair := ⟨Staircase.at_⟩

variable {M Y : ℕ}

/-- Step `ξ` (from `Γ(ξ-1)` to `Γ(ξ)`) goes west; it then goes *through* the position `(Γ(ξ-1))₁`. -/
def WestAt (Γ : Staircase M Y) (ξ : ℕ) (j : ℤ) : Prop :=
  1 ≤ ξ ∧ ξ ≤ M + Y ∧ (Γ (ξ - 1)).1 = j ∧ (Γ ξ).1 = j - 1

/-- Step `ξ` goes north *through* the key `k`, from `k-1` to `k`. -/
def NorthAt (Γ : Staircase M Y) (ξ : ℕ) (k : ℤ) : Prop :=
  1 ≤ ξ ∧ ξ ≤ M + Y ∧ (Γ (ξ - 1)).2 = k - 1 ∧ (Γ ξ).2 = k

/-- "`u` on the diagonal of `Γ(s)` is *under* `Γ` if `u ≤ Γ(s)`".  The text then shows that `u ≤ Γ(t)` for any
`t` is enough; we take this as the definition, and `under_iff_diag` (file `DStair`) is the text's version. -/
def Under (Γ : Staircase M Y) (u : Pair) : Prop := ∃ t ≤ M + Y, u ≤ Γ t

/-- `Γ ≤ Γ'`: `Γ(s) ≤ Γ'(s)` for all `s`. -/
def StLe (Γ Γ' : Staircase M Y) : Prop := ∀ s ≤ M + Y, Γ s ≤ Γ' s

/-- `u` is a vertex of `Γ`. -/
def OnSt (Γ : Staircase M Y) (u : Pair) : Prop := ∃ s ≤ M + Y, Γ s = u

/-- `K(s,t) = ch(Γ(s), Γ'(t))`. -/
def KM (P : Finset Pair) (Γ Γ' : Staircase M Y) (s t : ℕ) : ℤ := ch P (Γ s) (Γ' t)

/-- `π` is the permutation of `{1,…,N}` of Lemma "Kernel" with equation (kernel). -/
structure IsKernel (P : Finset Pair) (Γ Γ' : Staircase M Y) (π : ℕ → ℕ) : Prop where
  bij : Set.BijOn π (Set.Icc 1 (M + Y)) (Set.Icc 1 (M + Y))
  eq : ∀ s ≤ M + Y, ∀ t ≤ M + Y,
    KM P Γ Γ' s t = -(Γ s).2 - ((M : ℤ) - (Γ' t).1) + (((Finset.Icc 1 s).filter fun ξ => π ξ ≤ t).card : ℤ)

/-- A strip: a set of points past `Γ` and under `Γ'`. -/
structure IsStrip (Γ Γ' : Staircase M Y) (A : Finset Pair) : Prop where
  pts : PointSet M Y A
  past : ∀ c ∈ A, ¬ Under Γ c
  under : ∀ c ∈ A, Under Γ' c

/-! Small checks that the definitions are the intended ones. -/

/-- The points (1,3), (2,1), (3,4): the longest chain has length 2. -/
example : len {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} = 2 := by decide
/-- Scores between vertices: `(0,0) → (3,4)` is 2, `(1,0) → (3,3)` is 1, and a start that is too far right
by 2 and too high by 1 has the score `-3`. -/
example : ch {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} (0, 0) (3, 4) = 2 := by decide
example : ch {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} (1, 0) (3, 3) = 1 := by decide
example : ch {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} (3, 4) (1, 3) = -3 := by decide

end RangeLIS.PaperText.Legs
