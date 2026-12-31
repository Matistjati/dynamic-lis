module

public import RangeLIS.BelowHalf.Order
public import RangeLIS.BelowHalf.OrderMask
public import RangeLIS.BelowHalf.GridPhase

/-!
# Part 3, orders: the matrices and masks of the grid

All matrices that the structure maximizes over are scores of one grid between vertices that go **northwest** (`NW`: column weakly decreasing,
height weakly increasing) with their index: `gridMat Z I J s t` has the entry `score Z (s i) (t j)` for `i` in `I`, `j` in `J` and `s i ≤ t j`.
Instances: the strip `H(i, j)` (`s i = (a, i)`, `t j = (b, j)`), and the two legs `A(i, p)`, `B(p, j)`, where the marks are one of the two
families.

* **`gridMat_inc`**: increasing differences, missing entries included.
* **`gridMat_raised`**, **`gridMat_box`**: one point more is one added to the entries of a mask.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Ord

open WaveLIS

variable {Z : List Point} {I J : ℤ → Prop} {s t : ℤ → Point}

/-- Scores between two families of vertices. -/
def gridMat (Z : List Point) (I J : ℤ → Prop) (s t : ℤ → Point) : PMat := ⟨fun i j => (I i ∧ J j) ∧ s i ≤ t j, fun i j => score Z (s i) (t j)⟩

/-- The vertices go northwest with their index. -/
def Northwest (I : ℤ → Prop) (s : ℤ → Point) : Prop := ∀ i j, I i → I j → i ≤ j → NW (s i) (s j)

theorem gridMat_inc (hZ : Sorted Z) (hs : Northwest I s) (ht : Northwest J t) : (gridMat Z I J s t).Inc := by
  rintro i i' j j' h1 h2 ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩
  obtain ⟨h3, h4, h5⟩ := grid_monge hZ (hs i i' a1 b1 h1) (ht j j' b2 a2 h2) a3 b3
  exact ⟨⟨⟨⟨a1, b2⟩, h3⟩, ⟨⟨b1, a2⟩, h4⟩⟩, h5⟩

/-- The entries that the point `z` changes. -/
def gridMask (Z : List Point) (z : Point) (I J : ℤ → Prop) (s t : ℤ → Point) : ℤ → ℤ → Prop := fun i j => (I i ∧ J j) ∧ Changed Z z (s i) (t j)

/-- The higher state is the one with the point. -/
theorem gridMat_raised (hZ : Sorted Z) (z : Point) : Raised (gridMat (Z.erase z) I J s t) (gridMat Z I J s t) (gridMask Z z I J s t) := by
  refine fun i j => ⟨Iff.rfl, fun ⟨h, _⟩ => ⟨fun ⟨_, hd⟩ => ?_, fun hd => ?_⟩⟩
  · have := score_erase_unit hZ z (s i) (t j)
    simp only [gridMat]; unfold Changed at hd; omega
  · have h1 := score_erase_le hZ z (s i) (t j)
    have h2 : ¬ Changed Z z (s i) (t j) := fun h' => hd ⟨h, h'⟩
    simp only [gridMat]; unfold Changed at h2; omega

/-- The indices between two members are members. -/
def Convex (I : ℤ → Prop) : Prop := ∀ i j k, I i → I k → i ≤ j → j ≤ k → I j

theorem gridMat_box (hZ : Sorted Z) (z : Point) (hI : Convex I) (hJ : Convex J) (hs : Northwest I s) (ht : Northwest J t) :
    Box (gridMask Z z I J s t) := by
  rintro i j k l i' j' ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩ h1 h2 h3 h4
  have c1 := hI i i' k a1 b1 h1 h2
  have c2 := hJ j j' l a2 b2 h3 h4
  exact ⟨⟨c1, c2⟩, point_box hZ a3 b3 (hs _ _ a1 c1 h1) (hs _ _ c1 b1 h2) (ht _ _ a2 c2 h3) (ht _ _ c2 b2 h4)⟩

/-- A changed entry is there. -/
theorem gridMask_ok (hZ : Sorted Z) {z : Point} {i j : ℤ} (h : gridMask Z z I J s t i j) : (gridMat Z I J s t).ok i j := by
  obtain ⟨h1, h2⟩ := changed_dom hZ h.2
  exact ⟨h.1, ⟨h1.1.le.trans h2.1, h1.2.le.trans h2.2⟩⟩

/-! ### Strips -/

theorem column_nw (a : ℤ) (I : ℤ → Prop) : Northwest I fun i => (a, i) := fun _ _ _ _ h => ⟨le_rfl, h⟩

end RangeLIS.BelowHalf.Ord
