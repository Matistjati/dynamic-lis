import RangeLIS.Curve.IClaims

/-!
# The induction for the interior: what a parent reads off the claims of a child

**Paper:** `thm:levels`.

`Life.priced`: both rows of the table give the first row with `max hi lo`, in the interior `F³ J_i`, the form of (25) and of the exterior.  `Claims.total`: **(33)**, `I_h(m) ≲ m + S` and `U_h ≲ S` together, for every prefix of the life.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

variable {N : Num} {K k D now : ℕ} {W : Truth} {I : Place} {M : Meaning}

theorem Life.priced (h : Life N K W I now M) : High4.Priced M.G N.S M.recs M.PC K K (max N.hi N.lo) := by
  refine ⟨fun s g hg hl => (h.rows.few s g hg hl).1, fun s g hg hl C hC => ?_⟩
  cases e : M.low C
  · refine (h.rows.high s g hg hl C hC e).1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _)))
  · exact (h.rows.low s g hg hl C hC e).1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _)))

/-- **(33)**: all work until the present date is at most `8 K² (m + S)` and `48 K⁴ S` for each event, for `m` points at the birth. -/
theorem Claims.total {A : Maker} {Z : Spec A} {r : Script A} (h : Claims N K A Z W r) (hK : 1 ≤ K) (hk : r.Upto k D) :
    r.work W.seed k ≤ 8 * K ^ 2 * ((r.I.pop W r.I.D₀).card + N.S) + 48 * K ^ 4 * N.S * r.I.loc W D := by
  obtain ⟨Qs, hr, -, hQ⟩ := h.life.ruled
  obtain ⟨a, pa⟩ := h.paid
  obtain ⟨δ, ρ, U, m, ⟨h1, h2, h3, h4⟩, hi⟩ := pa.inner
  have hS := hr.pos.1
  have hL := h.life.levels
  refine (pa.work k D hk).trans ((height_step h.life.good hr pa.prices hi _).trans ?_)
  have e0 : ((Z.of W r).recs 0).card ≤ (r.I.pop W r.I.D₀).card := by rw [h.life.start]; exact Finset.card_image_le
  have e1 : N.S ^ 2 / Qs ≤ K * N.S := by
    refine Nat.div_le_of_le_mul ?_
    calc N.S ^ 2 = N.S * N.S := by ring
      _ ≤ (K * Qs) * N.S := Nat.mul_le_mul_right _ hQ
      _ = Qs * (K * N.S) := by ring
  have k2 : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
  have k3 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have k4 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  have e2 : rate (Z.of W r).G N.S Qs K ≤ 8 * K * K ^ 2 * (N.S + K * N.S + N.S) := by
    unfold rate
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)) (by omega)
  have e3 : δ + 2 * ρ + m * U ≤ K * N.S + 2 * (K * N.S) + K * (K * N.S) := by
    have := Nat.mul_le_mul h4 h3; omega
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ ?_)
  · calc 8 * K * (Z.of W r).G.levels * (((Z.of W r).recs 0).card + N.S) ≤ 8 * K * K * ((r.I.pop W r.I.D₀).card + N.S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) (by omega)
      _ = _ := by ring
  · calc _ ≤ 8 * K * K ^ 2 * (N.S + K * N.S + N.S) + K * (K * N.S + 2 * (K * N.S) + K * (K * N.S)) := Nat.add_le_add e2 (Nat.mul_le_mul hL e3)
      _ = (16 * K ^ 3 + 8 * K ^ 4 + 3 * K ^ 2 + K ^ 3) * N.S := by ring
      _ ≤ 48 * K ^ 4 * N.S := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.Curve.Ind
