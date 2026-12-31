module

public import RangeLIS.BelowHalf.LiveFresh

/-!
# Part 5: the new gaps (`addTwo` of `LiveDefs.lean` and `minima_step` of `MeetStep.lean`)

The minimum of a row falls by one if a minimizer of the **lower** state is on the mask and outside `J`, and rises by one if a minimizer of the **higher** state is in `J`
and outside the mask. Each set of rows is a union of two intervals; where these overlap, the change is still made once.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K K' U : ℕ} {S : Shape} {M M' : Mat} {b b' G G' p q p' q' α β g₀ : ℤ → ℤ} {E : Event} {A : ℤ → ℤ → Prop}
  {I I' : ℤ → Steps (ℤ × ℤ)}

/-- What is used of the store of the gaps. -/
def Adds (B : Base) (g₀ : ℤ → ℤ) (U : ℕ) : Prop := ∀ v H, Vec.Is True g₀ B.lo B.hi v H → ∀ l h c,
  Vec.Is True g₀ B.lo B.hi (v.add B.z l h c).val (fun i => if l ≤ i ∧ i ≤ h then H i + c else H i) ∧ (v.add B.z l h c).cost ≤ U

theorem addTwo_spec (hU : Adds B g₀ U) {v : Vec} {H : ℤ → ℤ} (hv : Vec.Is True g₀ B.lo B.hi v H) (r s : ℤ × ℤ) (c : ℤ) :
    Vec.Is True g₀ B.lo B.hi (addTwo B.z v r s c).val (fun i => H i + if (r.1 ≤ i ∧ i ≤ r.2) ∨ s.1 ≤ i ∧ i ≤ s.2 then c else 0) ∧
      (addTwo B.z v r s c).cost ≤ 2 * U := by
  by_cases h : r.1 ≤ r.2 ∧ s.1 ≤ s.2 ∧ max r.1 s.1 ≤ min r.2 s.2
  · obtain ⟨h1, h2⟩ := hU v H hv (min r.1 s.1) (max r.2 s.2) c
    simp only [addTwo, ite_eq_left h]
    refine ⟨h1.congr fun i _ _ => ?_, by omega⟩
    split_ifs <;> omega
  · obtain ⟨h1, h2⟩ := hU v H hv r.1 r.2 c
    obtain ⟨h3, h4⟩ := hU _ _ h1 s.1 s.2 c
    simp only [addTwo, ite_eq_right h, val_bind, cost_bind]
    refine ⟨h3.congr fun i _ _ => ?_, by omega⟩
    split_ifs <;> omega

/-- The four intervals of `edit`: `d₁`, `d₂` where the minimum falls and `e₁`, `e₂` where it rises. -/
structure Turns (S : Shape) (M : Mat) (G : ℤ → ℤ) (M' : Mat) (G' : ℤ → ℤ) (A : ℤ → ℤ → Prop) (J d₁ d₂ e₁ e₂ : ℤ × ℤ) : Prop where
  falls : ∀ z, S.Row z → ((∃ y, Sits S M G z y ∧ A z y ∧ ¬ (J.1 ≤ y ∧ y < J.2 + 1)) ↔ (d₁.1 ≤ z ∧ z ≤ d₁.2) ∨ d₂.1 ≤ z ∧ z ≤ d₂.2)
  rises : ∀ z, S.Row z → ((∃ y, Sits S M' G' z y ∧ (J.1 ≤ y ∧ y < J.2 + 1) ∧ ¬ A z y) ↔ (e₁.1 ≤ z ∧ z ≤ e₁.2) ∨ e₂.1 ≤ z ∧ z ≤ e₂.2)

theorem turns (F : Fr B n κ S) (hM : Rising S M) (hM' : Rising S M') (hE : Edit S M M' A) (H : Rows S K M G p q I) (H' : Rows S K' M' G' p' q' I')
    (D : Marks E κ S A α β) (J : ℤ × ℤ) :
    Turns S M G M' G' A J (meets B I E B.x0 (J.1 - 1)).val (meets B I E (J.2 + 1) B.x1).val
      (if J.1 ≤ J.2 then below B I' E J.1 J.2 else pure (B.lo + 1, B.lo)).val (if J.1 ≤ J.2 then above B I' E J.1 J.2 else pure (B.lo + 1, B.lo)).val := by
  constructor
  · intro z hz
    rw [← (meets_spec F hM hM' hE H D B.x0 (J.1 - 1)).1 z hz, ← (meets_spec F hM hM' hE H D (J.2 + 1) B.x1).1 z hz]
    constructor
    · rintro ⟨y, h1, h2, h3⟩
      have := F.col.1 (F.good.first h1.1)
      by_cases h : y < J.1
      · exact Or.inl ⟨y, h1, h2, by omega, by omega⟩
      · exact Or.inr ⟨y, h1, h2, by omega, by omega⟩
    · rintro (⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩) <;> exact ⟨y, h1, h2, by omega⟩
  · intro z hz
    by_cases hJ : J.1 ≤ J.2
    · simp only [ite_eq_left hJ]
      rw [← (below_spec F hM' H' D hJ).1 z hz, ← (above_spec F hM' H' D hJ).1 z hz]
      constructor
      · rintro ⟨y, h1, h2, h3⟩
        rw [D.ends.mem z hz] at h3
        by_cases h : y < α z
        · exact Or.inl ⟨y, h1, h, h2⟩
        · exact Or.inr ⟨y, h1, by omega, h2⟩
      · rintro (⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩) <;> refine ⟨y, h1, h3, ?_⟩ <;> rw [D.ends.mem z hz]
        · omega
        · have := D.ends.le z hz; omega
    · simp only [ite_eq_right hJ, val_pure]
      exact ⟨fun ⟨y, _, h, _⟩ => by omega, fun h => by omega⟩

/-- **The new minima.** `x`, `x'` are minimizers of the row in the lower and in the higher state. -/
theorem gaps_step (hS : S.Good) (hE : Edit S M M' A) {J d₁ d₂ e₁ e₂ : ℤ × ℤ} (hJ : Grows S G G' fun x => J.1 ≤ x ∧ x < J.2 + 1)
    (T : Turns S M G M' G' A J d₁ d₂ e₁ e₂) {z x x' : ℤ} (hz : S.Row z) (hx : Sits S M G z x) (hx' : Sits S M' G' z x') :
    G' x' - M' z x' = G x - M z x + (if (d₁.1 ≤ z ∧ z ≤ d₁.2) ∨ d₂.1 ≤ z ∧ z ≤ d₂.2 then -1 else 0) +
      if (e₁.1 ≤ z ∧ z ≤ e₁.2) ∨ e₂.1 ≤ z ∧ z ≤ e₂.2 then 1 else 0 := by
  have h1 := change_down hS hE hJ hx hx'
  have h2 := change_up hS hE hJ hx hx'
  obtain ⟨h3, h4⟩ := change_unit hS hE hJ hx hx'
  rw [T.falls z hz] at h1
  rw [T.rises z hz] at h2
  split_ifs with c d d
  · have := h1.2 c; have := h2.2 d; omega
  · have := h1.2 c; omega
  · have := h2.2 d; omega
  · have := mt h1.1 c; have := mt h2.1 d; omega

end RangeLIS.BelowHalf.Dual
