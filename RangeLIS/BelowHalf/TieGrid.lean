module

public import RangeLIS.BelowHalf.OrderGrid
public import RangeLIS.BelowHalf.TieUnion
public import RangeLIS.BelowHalf.MeetStep

/-!
# What `Meet*.lean` and `Tie*.lean` assume holds for the matrices of the grid

`gridMat`, `gridMask` are in `OrderGrid.lean`: scores between two families of vertices that go northwest, and the entries that one point changes. The
two legs of a layer and the strip of a leaf or low rectangle are of this kind.

* `strip_shape`, `strip_good`, `strip_rising`, `strip_edit`: the global problem of one name in a small piece: sites `l ≤ t < m`, terminals `t ≤ j < m`.
* `term_grows`: the change of a term alone is one interval of its terminals.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

open WaveLIS (Point score Sorted Changed NW)
open Ord (gridMat gridMask Northwest Convex)

variable {Z : List Point} {I J : ℤ → Prop} {s t : ℤ → Point} {S : Shape}

/-! ### The strip of one name -/

/-- Sites `l ≤ t < m`, terminals `t ≤ j < m`. -/
def strip_shape (l m : ℤ) : Shape := ⟨l, m, m, id⟩

theorem strip_good (l m : ℤ) : (strip_shape l m).Good := ⟨fun _ _ _ _ h => h, fun _ h => h.2⟩

theorem strip_rising (hZ : Sorted Z) {a c : ℤ} (hac : a ≤ c) (l m : ℤ) : Rising (strip_shape l m) (strip Z a c) :=
  fun _ _ _ _ _ h1 f h2 _ => strip_monge hZ hac h1 f.2.1 h2

theorem strip_edit (hZ : Sorted Z) (z : Point) (a c l m : ℤ) :
    Edit (strip_shape l m) (strip (Z.erase z) a c) (strip Z a c) fun i j => (strip_shape l m).Row i ∧ j < m ∧ Changed Z z (a, i) (c, j) where
  sub i j h := by
    obtain ⟨h1, h2⟩ := WaveLIS.changed_dom hZ h.2.2
    exact ⟨h.1, h1.2.le.trans h2.2, h.2.1⟩
  box := by
    rintro i i' j j' x y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h1 h2 h3 h4
    exact ⟨⟨a1.1.trans h1, h2.trans_lt b1.2⟩, h4.trans_lt b2, WaveLIS.point_box hZ a3 b3 ⟨le_rfl, h1⟩ ⟨le_rfl, h2⟩ ⟨le_rfl, h3⟩ ⟨le_rfl, h4⟩⟩
  gain i j h := by
    have h1 := WaveLIS.score_erase_unit hZ z (a, i) (c, j)
    have h2 := h.2.2
    unfold Changed at h2; unfold strip; omega
  same i j f h := by
    have h1 := WaveLIS.score_erase_le hZ z (a, i) (c, j)
    have h2 : ¬ Changed Z z (a, i) (c, j) := fun h' => h ⟨f.1, f.2.2, h'⟩
    unfold Changed at h2; unfold strip; omega

/-! ### Layers -/

/-- **The change of a term alone is one interval.** -/
theorem term_grows {M M' : Mat} {A : ℤ → ℤ → Prop} {b V V' : ℤ → ℤ} {c e : ℤ} (hS : S.Good) (hl : S.lo ≤ S.hi) (hs : S.lo ≤ c) (he : e ≤ S.hi)
    (hE : Edit S M M' A) (hM' : Rising S M') (hV : Top (S.cut c e) b M V) (hV' : Top (S.cut c e) b M' V') :
    ∃ l r, Grows (S.cut c e) V V' fun x => l ≤ x ∧ x < r := by
  obtain ⟨α, β, ha, hb, h⟩ := hE.exists_cols hl
  exact grows_of (hS.cut hs he) ((raised_edit b hE).cut hs he) (hM'.cut hs he) hV hV' ha hb fun z x _ => h z x

end RangeLIS.BelowHalf.Meet
