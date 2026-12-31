import RangeLIS.BelowHalf.StoreVec

/-!
# The first and the last zero of a store (the text follows the library: `Vec.firstLe`, `Vec.lastLe`)
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf.Store RangeLIS.Steps
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3 (first last)

/-- The first zero of `F` in `l … h`, or `none`. -/
def FirstZero (F : ℤ → ℤ) (l h : ℤ) : Option ℤ → Prop
  | none => ∀ i, l ≤ i → i ≤ h → F i ≠ 0
  | some i => (l ≤ i ∧ i ≤ h ∧ F i = 0) ∧ ∀ j, l ≤ j → j < i → F j ≠ 0

/-- The last zero. -/
def LastZero (F : ℤ → ℤ) (l h : ℤ) : Option ℤ → Prop
  | none => ∀ i, l ≤ i → i ≤ h → F i ≠ 0
  | some i => (l ≤ i ∧ i ≤ h ∧ F i = 0) ∧ ∀ j, i < j → j ≤ h → F j ≠ 0

/-- What the two programs are: "binary search with the minima over the prefixes of the interval, … over its suffixes". -/
theorem zeros_program (C : Cold) (v : Vec) (l h : ℤ) :
    v.firstLe C l h 0 = (do let i ← first l h (fun i => do let m ← v.least C l i; return decide (m ≤ 0)); return if i ≤ h then some i else none) ∧
      v.lastLe C l h 0 = (do let i ← last l h (fun i => do let m ← v.least C i h; return decide (m ≤ 0)); return if l ≤ i then some i else none) := ⟨rfl, rfl⟩

/-- "If the function is never negative, then the first zero in an interval is found by binary search with the minima over the prefixes of the interval, and the last one with the minima over its suffixes": in `Õ(1)` steps. -/
theorem store_zeros {inv : Prop → (ℤ → ℤ) → ℤ → ℤ → Vec → (ℤ → ℤ) → Prop} {P : Price} (H : VecGood inv P) {n κ : ℕ} {lo hi : ℤ} {C : Cold} {f F : ℤ → ℤ} {v : Vec} {l h : ℤ}
    (h1 : lo ≤ hi) (h2 : hi - lo ≤ n) (hC : C.Reads κ lo hi f) (hm : C.Mins lo hi f) (hv : inv True f lo hi v F) (hF : ∀ i, lo ≤ i → i ≤ hi → 0 ≤ F i) (hl : lo ≤ l) (hh : h ≤ hi) :
    (FirstZero F l h (v.firstLe C l h 0).val ∧ (v.firstLe C l h 0).cost ≤ P.unit n κ) ∧ LastZero F l h (v.lastLe C l h 0).val ∧ (v.lastLe C l h 0).cost ≤ P.unit n κ := by
  obtain ⟨⟨a, b⟩, c, d⟩ := (((H n κ lo hi C f h1 h2 hC).2 True v F (fun _ => hm) hv).2.2.2 trivial).2 l h 0 hl hh
  refine ⟨⟨?_, b⟩, ?_, d⟩
  · revert a
    cases (v.firstLe C l h 0).val with
    | none => exact fun a i x y e => by have := a i x y; omega
    | some i => exact fun ⟨⟨x, y, z⟩, w⟩ => ⟨⟨x, y, le_antisymm z (hF i (by omega) (by omega))⟩, fun j p q e => by have := w j p q; omega⟩
  · revert c
    cases (v.lastLe C l h 0).val with
    | none => exact fun a i x y e => by have := a i x y; omega
    | some i => exact fun ⟨⟨x, y, z⟩, w⟩ => ⟨⟨x, y, le_antisymm z (hF i (by omega) (by omega))⟩, fun j p q e => by have := w j p q; omega⟩

/-- The library has such a store. -/
theorem store_exists : ∃ inv, ∃ P : Price, VecGood inv P := by
  obtain ⟨P, h⟩ := vecGood
  exact ⟨_, P, h⟩

end RangeLIS.PaperText.Below
