import RangeLIS.Curve.OTool

/-!
# One whole life of a low cell

**Paper:** `lem:low-step`.

`life_spec`: after the birth and all events until `v` the state is a `Stand`, for the bill `≲ S + p + S c`; at every date `w` on the way `last` is what it stays.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.PaperText.Below (bits)

variable {A : Maker} {Y : Spec A} {B : ℕ} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt} {M' : Ind.Num} {κ₀ K κ nn : ℕ}

/-- The constant of the bill. -/
noncomputable def lifeU (nn K : ℕ) : ℕ := 3000 * (openU nn K + birthU nn + evU nn + 1) * (K ^ 4 + 1)

theorem life_spec (h : Cell W I N C p u now Z) (f : Fit N M') (lo : FitLo N M')
    (E : Env Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) M' u now (vb N p W.n) N.S κ₀ K)
    (big : W.n ^ 4 ≤ nn ∧ 64 * (W.n + 2) ≤ nn ∧ p + 1 ≤ nn ∧ rowG W I N C p Z false ≤ nn ∧ rowG W I N C p Z true ≤ nn) (kap : openGood.1.unit nn 0 ≤ κ) (hκ₀ : ap nn + tp nn + κ ≤ κ₀) (size : p ≤ W.n + W.es.length) :
    let life := fun w => (do let x ← bornT A N W.seed (bits W.n) p I C u Z; Comp.runT ev₁ ((span I C u).dated W u w) x : Steps (Cross A))
    (∃ O kl rs, Stand Y W I N C p u now Z M' κ₀ K κ nn now (life now).val O kl rs) ∧ (life now).cost ≤ lifeU nn K * (N.S + p) + lifeU nn K * N.S * (span I C u).loc W now ∧
      ∀ w, u ≤ w → w ≤ now → ∀ t, u ≤ t → t ≤ w → ((life now).val.lastT t).val = ((life w).val.lastT t).val := by
  intro life
  have hK := h.one_le f E
  have hS := f.S.2
  have hL := f.one.2.1
  have n1 : W.n ≤ nn := by have := big.2.1; omega
  obtain ⟨O₀, k₀, r₀, L₀, l1, c₀⟩ := born_spec (κ := κ) h hL hS f.one.2.2.1 E hK ⟨f.S.1, by omega, f.one.2.2.2⟩ ⟨big.1, n1, big.2.2.2⟩ big.2.2.1 kap hκ₀
  set x₀ := bornT A N W.seed (bits W.n) p I C u Z with ex
  have pH : 1 ≤ period N p := by
    have := period_le (N := N) (p := p) (by omega)
    have dp : p ≤ N.D * p := Nat.le_mul_of_pos_left _ f.one.2.2.1
    have l := h.large
    by_contra q
    have z : period N p = 0 := by omega
    rw [z, Nat.zero_mul] at this; omega
  have hc : (span I C u).loc W now ≤ p + 1 := ((Nat.le_mul_of_pos_right _ (by omega)).trans h.quota).trans (Nat.le_succ p)
  have run := fun {D₁ D₂ : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A} (L : Live Y W I C _ _ _ _ u (vb N p W.n) N.S κ₀ (bits W.n) (period N p) (p + 1) κ (periodGood.1.unit nn 0) D₁ x O kl rs) (h12 : D₁ ≤ D₂) (h2 : D₂ ≤ now) =>
    run_spec L E hK ⟨f.S.1, by omega, f.one.2.2.2⟩ pH hc ⟨big.1, n1, big.2.2.2⟩ big.2.2.1 kap hκ₀ h12 h2
  have lv : ∀ w, (life w).val = (Comp.runT ev₁ ((span I C u).dated W u w) x₀.val).val := fun w => rfl
  refine ⟨?_, ?_, fun w w1 w2 t t1 t2 => ?_⟩
  · obtain ⟨O, kl, rs, L, -, -⟩ := run L₀ h.dates.1 le_rfl
    exact ⟨O, kl, rs, h, f, lo, E, by rw [lv]; exact L, hK, le_rfl, big, kap, size⟩
  · obtain ⟨O, kl, rs, L, -, c₁⟩ := run L₀ h.dates.1 le_rfl
    have w := h.kids_work f hK E L.inv le_rfl
    have t := L.total
    obtain ⟨-, d2⟩ := h.division hL hS
    have gg := groups_le hL (d2 false).1.2.2 (d2 true).1.2.2
    have o1 := h.op_events (nn := nn) f hK
    have o2 := h.op_first (nn := nn) f hK
    have LS := h.LS f
    have e : (life now).cost = x₀.cost + (Comp.runT ev₁ ((span I C u).dated W u now) x₀.val).cost := rfl
    rw [e]
    rw [l1] at c₁
    refine bill_num (H := period N p) (k := O.length - 1) (G := rowG W I N C p Z false + rowG W I N C p Z true) (L := N.L) hK (by omega) ?_ c₁ w o1 o2 (by omega) (by omega) ((Nat.le_mul_of_pos_right _ (by omega)).trans LS) (by have := h.large; omega)
    refine c₀.trans (le_of_eq ?_)
    rw [Nat.add_assoc p]
    try rfl
  · obtain ⟨O, kl, rs, L, -, -⟩ := run L₀ w1 w2
    obtain ⟨O', kl', rs', L', ⟨Z', e, hZ⟩, -⟩ := run L w2 le_rfl
    have ev : (life now).val = (Comp.runT ev₁ ((span I C u).dated W w now) (Comp.runT ev₁ ((span I C u).dated W u w) x₀.val).val).val := by
      rw [lv, dated_split (span I C u) w2 w1, (runT_append _ _ _ _).1]
    rw [ev, lv]
    exact last_same L L' e hZ t1 t2

end RangeLIS.Curve.Low
