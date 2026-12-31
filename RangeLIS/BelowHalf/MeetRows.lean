module

public import RangeLIS.BelowHalf.MeetMask

/-!
# One live weighted maximum: which rows have a minimizer on, below or above the mask

`I_z = [p z, q z)` are the minimizers of `f_z`, `A_z = [α z, β z)` the mask row, `K = [k, l)` a nonempty interval of arguments. `p`, `q` do
not decrease and `α`, `β` do not increase, so each comparison below changes at most once along the rows.

* `meet_iff`: `I_z ∩ A_z ∩ K ≠ ∅` is six comparisons of ends and `A_z ≠ ∅`. The comparisons alone hold on an interval of rows.
* **`meet_convex`**: in the **lower** state the rows with `I_z ∩ A_z ∩ K ≠ ∅` form an interval. `G` can be any function here.
* `meet_find`: so they are all rows between the first and the last nonempty mask row among those that pass the comparisons.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M M' : Mat} {G p q α β : ℤ → ℤ} {A : ℤ → ℤ → Prop} {k l : ℤ}

/-- The comparisons that are true first and false later along the rows. -/
def Early (p β : ℤ → ℤ) (k l z : ℤ) : Prop := p z < β z ∧ p z < l ∧ k < β z

/-- The comparisons that are false first and true later along the rows. -/
def Late (q α : ℤ → ℤ) (k l z : ℤ) : Prop := α z < q z ∧ α z < l ∧ k < q z

theorem early_down (hp : Up S p) (hβ : Down S β) {s t : ℤ} (hs : S.Row s) (ht : S.Row t) (h : s ≤ t) :
    Early p β k l t → Early p β k l s := by
  rintro ⟨a, b, c⟩
  have := hp s t hs ht h
  have := hβ s t hs ht h
  exact ⟨by omega, by omega, by omega⟩

theorem late_up (hq : Up S q) (hα : Down S α) {s t : ℤ} (hs : S.Row s) (ht : S.Row t) (h : s ≤ t) :
    Late q α k l s → Late q α k l t := by
  rintro ⟨a, b, c⟩
  have := hq s t hs ht h
  have := hα s t hs ht h
  exact ⟨by omega, by omega, by omega⟩

/-- Among the rows only an empty mask row prevents a common point, once each lower end is below each upper end of another interval. -/
theorem meet_iff (hS : S.Good) (hI : SitEnds S M G p q) (hA : MaskEnds S A α β) (hk : k < l) {z : ℤ} (hz : S.Row z) :
    (∃ x, Sits S M G z x ∧ A z x ∧ k ≤ x ∧ x < l) ↔ (Early p β k l z ∧ Late q α k l z) ∧ ∃ x, A z x := by
  have ne := ends_ne hS hI hz
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    have a := (hI z hz x).1 h1
    have c := (hA.mem z hz x).1 h2
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, x, h2⟩
  · rintro ⟨⟨⟨a1, a2, a3⟩, c1, c2, c3⟩, x, h⟩
    have h := (hA.mem z hz x).1 h
    refine ⟨max (max (p z) (α z)) k, (hI z hz _).2 ?_, (hA.mem z hz _).2 ?_, ?_, ?_⟩ <;> omega

/-- **Intersection lemma.** `M` is the lower matrix, `I_z` the minimizers for it. The rows with `I_z ∩ A_z ∩ K ≠ ∅` form an interval. -/
theorem meet_convex (hS : S.Good) (hM : Rising S M) (hM' : Rising S M') (hE : Edit S M M' A) (hI : SitEnds S M G p q)
    (hA : MaskEnds S A α β) {s t z x y : ℤ} (hx : Sits S M G s x) (ax : A s x) (hxk : k ≤ x) (hxl : x < l)
    (hy : Sits S M G t y) (ay : A t y) (hyk : k ≤ y) (hyl : y < l) (hs : s ≤ z) (ht : z ≤ t) :
    ∃ v, Sits S M G z v ∧ A z v ∧ k ≤ v ∧ v < l := by
  have hk : k < l := hxk.trans_lt hxl
  have rs := hx.1.1
  have rt := hy.1.1
  have rz : S.Row z := ⟨rs.1.trans hs, ht.trans_lt rt.2⟩
  have cs := ((meet_iff hS hI hA hk rs).1 ⟨x, hx, ax, hxk, hxl⟩).1
  have ct := ((meet_iff hS hI hA hk rt).1 ⟨y, hy, ay, hyk, hyl⟩).1
  obtain ⟨up1, up2⟩ := ends_up hS hM hI
  refine (meet_iff hS hI hA hk rz).2 ⟨⟨early_down up1 hA.high rz rt ht ct.1, late_up up2 hA.low rs rz hs cs.2⟩, ?_⟩
  rcases le_or_gt x y with h | h
  · exact ⟨x, hE.box s t x y z x ax ay hs ht le_rfl h⟩
  · -- exchange: both straight entries gain as well
    have hst := hs.trans ht
    obtain ⟨h1, h2⟩ := sits_swap hS hM hx hy hst h.le
    have sum := sits_swap_sum hS hM hx hy hst h.le
    have mono := hM' s t y x rs hst hy.1 h.le hx.1.2.2
    rw [hE.gain s x ax, hE.gain t y ay] at mono
    have g1 : A s y := by
      by_contra hc
      rw [hE.same s y h1.1 hc] at mono
      by_cases hd : A t x
      · rw [hE.gain t x hd] at mono; omega
      · rw [hE.same t x h2.1 hd] at mono; omega
    have g2 : A t x := by
      by_contra hd
      rw [hE.gain s y g1, hE.same t x h2.1 hd] at mono
      omega
    exact ⟨y, hE.box s t y x z y g1 g2 hs ht le_rfl h.le⟩

/-- **How to find the interval**: `c` and `d` are the first and the last nonempty mask rows among the rows that pass the comparisons. -/
theorem meet_find (hS : S.Good) (hM : Rising S M) (hM' : Rising S M') (hE : Edit S M M' A) (hI : SitEnds S M G p q)
    (hA : MaskEnds S A α β) (hk : k < l) {c d : ℤ}
    (hc : S.Row c ∧ (Early p β k l c ∧ Late q α k l c) ∧ ∃ x, A c x) (hd : S.Row d ∧ (Early p β k l d ∧ Late q α k l d) ∧ ∃ x, A d x)
    (out : ∀ z, S.Row z → (Early p β k l z ∧ Late q α k l z) → (∃ x, A z x) → c ≤ z ∧ z ≤ d) {z : ℤ} (hz : S.Row z) :
    (∃ x, Sits S M G z x ∧ A z x ∧ k ≤ x ∧ x < l) ↔ c ≤ z ∧ z ≤ d := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (meet_iff hS hI hA hk hz).1 h
    exact out z hz h1 h2
  · rintro ⟨h1, h2⟩
    obtain ⟨x, a1, a2, a3, a4⟩ := (meet_iff hS hI hA hk hc.1).2 hc.2
    obtain ⟨y, b1, b2, b3, b4⟩ := (meet_iff hS hI hA hk hd.1).2 hd.2
    exact meet_convex hS hM hM' hE hI hA a1 a2 a3 a4 b1 b2 b3 b4 h1 h2

/-! ### Off the mask, in either state -/

/-- A minimizer in `K` below the mask row. The first group is true first, the last comparison true later. -/
theorem below_iff (hS : S.Good) (hI : SitEnds S M G p q) (hk : k < l) {z : ℤ} (hz : S.Row z) :
    (∃ x, Sits S M G z x ∧ x < α z ∧ k ≤ x ∧ x < l) ↔ Early p α k l z ∧ k < q z := by
  have ne := ends_ne hS hI hz
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    have a := (hI z hz x).1 h1
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨max (p z) k, (hI z hz _).2 ⟨by omega, by omega⟩, by omega, by omega, by omega⟩

/-- A minimizer in `K` at or above the exclusive upper end of the mask row. -/
theorem above_iff (hS : S.Good) (hI : SitEnds S M G p q) (hk : k < l) {z : ℤ} (hz : S.Row z) :
    (∃ x, Sits S M G z x ∧ β z ≤ x ∧ k ≤ x ∧ x < l) ↔ Late q β k l z ∧ p z < l := by
  have ne := ends_ne hS hI hz
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    have a := (hI z hz x).1 h1
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨max (max (p z) k) (β z), (hI z hz _).2 ⟨by omega, by omega⟩, by omega, by omega, by omega⟩

end RangeLIS.BelowHalf.Meet
