import RangeLIS.Curve.TCellDefs

/-!
# T3: one box of the cell, by S2 with one factor

**Paper:** `lem:endpoints`, `thm:two-dates`.

`box_right`: if in every layer with all four contacts the four leg tests succeed, and the four corners have the change `c`, then the change is `c` on the whole box.  "S2 (6) and (10) give the tests, with no boundary case."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)

variable {E : List Leg} {x₀ x₁ z₀ z₁ : ℤ} {T : Bool → Mat} {g κ n : ℕ}

theorem Leg.on_may (l : Leg) (d : Bool) (x j p : ℤ) : (l.on d).May x j p ↔ l.May x j p := by cases d <;> rfl

/-- The pair is in the cell. -/
def InCell (x₀ x₁ z₀ z₁ : ℤ) (x j : ℤ) : Prop := (x₀ ≤ x ∧ x ≤ x₁) ∧ z₀ ≤ j ∧ j ≤ z₁

/-- The raw factor. -/
def rawF (x₀ x₁ z₀ z₁ : ℤ) (T : Bool → Mat) : Factor := ⟨InCell x₀ x₁ z₀ z₁, T⟩

/-- A layer in the words of S2. -/
def Leg.lay (l : Leg) (x₀ x₁ z₀ z₁ : ℤ) : Layer where
  FA := fun x p => (x₀ ≤ x ∧ x ≤ x₁) ∧ (l.1.base.p₀ ≤ p ∧ p ≤ l.1.base.p₁) ∧ x ≤ l.2.ht p
  FC := fun p j => (l.1.base.p₀ ≤ p ∧ p ≤ l.1.base.p₁) ∧ (z₀ ≤ j ∧ j ≤ z₁) ∧ l.2.ht p ≤ j
  A := fun d => (l.on d).2.A'
  C := fun d => (l.on d).2.C'

/-- The cell in the words of S2. -/
def highC (E : List Leg) (x₀ x₁ z₀ z₁ : ℤ) : Cell := ⟨⟨x₀, x₁, z₀, z₁⟩, E.length, fun γ => (E.get γ).lay x₀ x₁ z₀ z₁⟩

theorem lay_hits {l : Leg} {d : Bool} {x j p : ℤ} (h : InCell x₀ x₁ z₀ z₁ x j) : (l.lay x₀ x₁ z₀ z₁).Hits (rawF x₀ x₁ z₀ z₁ T) d x j p ↔ (l.on d).Hit (T d) x j p := by
  unfold Layer.Hits Leg.Hit
  rw [Leg.on_may]
  unfold Leg.May Leg.lay rawF
  dsimp only
  unfold InCell at h
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.2.1, h1.2.2, h2.2.2⟩, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨⟨h.1, h1.1, h1.2.1⟩, h1.1, h.2, h1.2.2⟩, h3⟩

theorem lay_first {l : Leg} (hl : l.Good x₀ x₁ z₀ z₁ (T true) κ n) (hA : Rising (l.1.base.shapeA x₀ x₁) l.2.A) : (l.lay x₀ x₁ z₀ z₁).first.Good := by
  have key : ∀ x p, (l.lay x₀ x₁ z₀ z₁).FA x p ↔ (l.1.base.shapeA x₀ x₁).Feas x p := by
    intro x p
    unfold Leg.lay Fixed.shapeA Shape.Feas Shape.Row; dsimp only
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := ((hl.solver.lo x h1.1 h1.2).2.1 p h2.1 h2.2).1 h3
      omega
    · rintro ⟨h1, h2, h3⟩
      have h4 := hl.solver.lo x (by omega) (by omega)
      have := (h4.2.1 p (by omega) (by omega)).2 h2
      omega
  refine ⟨fun a b c d hab hcd h1 h2 x j hx1 hx2 hj1 hj2 => ?_, fun e a b c d hab hcd h1 h2 => ?_, ?_⟩
  · have h1' : (l.lay x₀ x₁ z₀ z₁).FA a d := h1
    have h2' : (l.lay x₀ x₁ z₀ z₁).FA b c := h2
    show (l.lay x₀ x₁ z₀ z₁).FA x j
    obtain ⟨a1, a2, a3⟩ := h1'
    obtain ⟨b1, b2, b3⟩ := h2'
    have h4 := hl.solver.lo b b1.1 b1.2
    have := (h4.2.1 c b2.1 b2.2).1 b3
    have := (h4.2.1 j (by omega) (by omega)).2 (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · have h1' := (key a d).1 h1
    have h2' := (key b c).1 h2
    have hr : Rising (l.1.base.shapeA x₀ x₁) ((l.on e).2.A') := by cases e; exacts [hA, hl.risesA]
    exact hr a b c d h1'.1 hab h2' hcd h1'.2.2
  · refine ⟨|x₀| + |x₁| + |l.1.base.p₀| + |l.1.base.p₁|, fun x p h => ?_⟩
    have h' : (l.lay x₀ x₁ z₀ z₁).FA x p := h
    obtain ⟨a1, a2, _⟩ := h'
    have := abs_nonneg x₀; have := abs_nonneg x₁; have := abs_nonneg l.1.base.p₀; have := abs_nonneg l.1.base.p₁
    have := neg_abs_le x₀; have := le_abs_self x₁; have := neg_abs_le l.1.base.p₀; have := le_abs_self l.1.base.p₁
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

theorem lay_last {l : Leg} (hl : l.Good x₀ x₁ z₀ z₁ (T true) κ n) (hC : Rising (l.1.base.shapeC l.2.ht z₀ z₁) l.2.C) : (l.lay x₀ x₁ z₀ z₁).last.Good := by
  have key : ∀ p j, (l.lay x₀ x₁ z₀ z₁).FC p j ↔ (l.1.base.shapeC l.2.ht z₀ z₁).Feas p j := by
    intro p j
    unfold Leg.lay Fixed.shapeC Shape.Feas Shape.Row; dsimp only
    omega
  refine ⟨fun a b c d hab hcd h1 h2 x j hx1 hx2 hj1 hj2 => ?_, fun e a b c d hab hcd h1 h2 => ?_, ?_⟩
  · have h1' : (l.lay x₀ x₁ z₀ z₁).FC a d := h1
    have h2' : (l.lay x₀ x₁ z₀ z₁).FC b c := h2
    show (l.lay x₀ x₁ z₀ z₁).FC x j
    obtain ⟨a1, a2, a3⟩ := h1'
    obtain ⟨b1, b2, b3⟩ := h2'
    have h4 := hl.solver.hi c b2.1 b2.2
    have := (h4.2.1 b b1.1 b1.2).1 b3
    have := (h4.2.1 x (by omega) (by omega)).2 (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · have h1' := (key a d).1 h1
    have h2' := (key b c).1 h2
    have hr : Rising (l.1.base.shapeC l.2.ht z₀ z₁) ((l.on e).2.C') := by cases e; exacts [hC, hl.risesC]
    exact hr a b c d h1'.1 hab h2' hcd h1'.2.2
  · refine ⟨|z₀| + |z₁| + |l.1.base.p₀| + |l.1.base.p₁|, fun p j h => ?_⟩
    have h' : (l.lay x₀ x₁ z₀ z₁).FC p j := h
    obtain ⟨a1, a2, _⟩ := h'
    have := abs_nonneg z₀; have := abs_nonneg z₁; have := abs_nonneg l.1.base.p₀; have := abs_nonneg l.1.base.p₁
    have := neg_abs_le z₀; have := le_abs_self z₁; have := neg_abs_le l.1.base.p₀; have := le_abs_self l.1.base.p₁
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

theorem rawF_good (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) : (rawF x₀ x₁ z₀ z₁ T).Good := by
  refine ⟨fun a b c d _ _ h1 h2 x j _ _ _ _ => ?_, fun e a b c d hab hcd h1 h2 => ?_, ?_⟩
  · unfold rawF InCell at *; dsimp only at *; omega
  · have h1' : InCell x₀ x₁ z₀ z₁ a d := h1
    have h2' : InCell x₀ x₁ z₀ z₁ b c := h2
    unfold InCell at h1' h2'
    refine h.rises e a b c d ?_ hab ?_ hcd ?_
    · unfold full Shape.Row; dsimp only; omega
    · unfold full Shape.Feas Shape.Row; dsimp only; omega
    · unfold full; dsimp only; omega
  · refine ⟨|z₀| + |z₁| + |x₀| + |x₁|, fun p j h => ?_⟩
    have h' : InCell x₀ x₁ z₀ z₁ p j := h
    obtain ⟨a1, a2⟩ := h'
    have := abs_nonneg z₀; have := abs_nonneg z₁; have := abs_nonneg x₀; have := abs_nonneg x₁
    have := neg_abs_le z₀; have := le_abs_self z₁; have := neg_abs_le x₀; have := le_abs_self x₁
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

theorem highC_good (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) : (highC E x₀ x₁ z₀ z₁).Good (rawF x₀ x₁ z₀ z₁ T) := by
  have m : ∀ γ : Fin E.length, E.get γ ∈ E := fun γ => List.get_mem E γ
  refine ⟨fun x j hx => hx, h.some, fun γ => lay_first (h.layer _ (m γ)) (h.risesA _ (m γ)), fun γ => lay_last (h.layer _ (m γ)) (h.risesC _ (m γ)), fun γ d x p j hx h1 h2 => ?_, fun d x j hx => ?_⟩
  · have hm : (E.get γ).May x j p := ⟨h1.2.1, h1.2.2, h2.2.2⟩
    cases d
    · exact h.offer _ (m γ) x j p hx.1.1 hx.1.2 hx.2.1 hx.2.2 hm
    · exact (h.layer _ (m γ)).offer x j p hx.1.1 hx.1.2 hx.2.1 hx.2.2 hm
  · have := h.cover d x j hx.1.1 hx.1.2 hx.2.1 hx.2.2
    have e : ∀ γ : Fin E.length, (¬ ∃ p, ((highC E x₀ x₁ z₀ z₁).layer γ).Hits (rawF x₀ x₁ z₀ z₁ T) d x j p) ↔ ¬ ∃ p, ((E.get γ).on d).Hit (T d) x j p := fun γ =>
      not_congr (exists_congr fun p => lay_hits (l := E.get γ) hx)
    exact le_trans (le_of_eq (congrArg (100 * ·) (Nat.card_congr (Equiv.subtypeEquivRight e)))) this

end RangeLIS.Curve
