import RangeLIS.PaperText.CWalk

/-! # The counts behind the running times of `Local` (§"Changing the copy", §"Finding the interval of change") -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-- Equation (pivots): "a layer of a window `W` of scale `D` has at most `m_W/D` pivots." -/
theorem layer_card (P0 : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (D x : ℕ) : #(layer P0 W D x) * D ≤ #(inWin P0 W) := by
  unfold layer; split_ifs with h
  · simp
  · exact not_lt.1 h

/-- The displayed inequality of §"Changing the copy": `(r+1)(1 + D/S) ≤ M/D + M/S + 1 + D/S ≤ 1 + 3M/S` for `r ≤ M/D` and `S ≤ D ≤ M`. -/
theorem layer_time {S D M r : ℝ} (hS : 0 < S) (hSD : S ≤ D) (hDM : D ≤ M) (hr : r ≤ M / D) :
    (r + 1) * (1 + D / S) ≤ M / D + M / S + 1 + D / S ∧ M / D + M / S + 1 + D / S ≤ 1 + 3 * M / S := by
  have hD : 0 < D := hS.trans_le hSD
  have h1 : 0 ≤ D / S := (div_pos hD hS).le
  have h2 : M / D * (D / S) = M / S := by field_simp
  have h3 : M / D ≤ M / S := div_le_div_of_nonneg_left (hD.le.trans hDM) hS hSD
  have h4 : D / S ≤ M / S := div_le_div_of_nonneg_right hDM hS.le
  constructor
  · calc (r + 1) * (1 + D / S) ≤ (M / D + 1) * (1 + D / S) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = M / D + M / D * (D / S) + 1 + D / S := by ring
      _ = _ := by rw [h2]
  · have : 3 * M / S = 3 * (M / S) := by ring
    linarith

/-- The number of the pivots of a copy, summed over the scales, the windows and the layers: at most `4 M Q / S`. (The sum of `1/D` is at most `2/S`.) -/
theorem sum_layers {Q S M Y : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) {P0 : Finset (ℕ × ℕ)} (hP : IsPts M Y P0) (χ : Fin Q → ℕ) :
    ((∑ D ∈ (scales S M).filter (2 * S ≤ ·), ∑ W ∈ windows M Y P0 D, ∑ q : Fin Q, #(layer P0 W D (χ q)) : ℕ) : ℝ) ≤ 4 * M * Q / S := by
  classical
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : ∀ D ∈ (scales S M).filter (2 * S ≤ ·), (∑ W ∈ windows M Y P0 D, ∑ q : Fin Q, #(layer P0 W D (χ q)) : ℕ) ≤ (2 * M * Q : ℝ) * (1 / D) := by
    intro D hD
    have hsc := mem_scales.1 (mem_filter.1 hD).1
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (hsc.pos hS).1
    rw [mul_one_div, le_div_iff₀ hD0]
    have h2 : (∑ W ∈ windows M Y P0 D, ∑ q : Fin Q, #(layer P0 W D (χ q))) * D ≤ 2 * M * Q := by
      calc _ = ∑ W ∈ windows M Y P0 D, ∑ q : Fin Q, #(layer P0 W D (χ q)) * D := by simp only [sum_mul]
        _ ≤ ∑ W ∈ windows M Y P0 D, ∑ _q : Fin Q, #(inWin P0 W) := sum_le_sum fun W _ => sum_le_sum fun q _ => layer_card _ _ _ _
        _ = (∑ W ∈ windows M Y P0 D, #(inWin P0 W)) * Q := by rw [sum_mul]; exact sum_congr rfl fun W _ => by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ (lem_windows hS hY hP hsc).2.1.2.2.2
    exact_mod_cast h2
  have h3 : ∑ D ∈ (scales S M).filter (2 * S ≤ ·), (1 / (D : ℝ)) ≤ 2 / S := by
    have hsub : (scales S M).filter (2 * S ≤ ·) ⊆ (range (M+1)).image fun i => S * 2 ^ i := fun D hD => by
      obtain ⟨i, h, h'⟩ := mem_scales.1 (mem_filter.1 hD).1
      refine mem_image.2 ⟨i, mem_range.2 ?_, h.symm⟩
      have a : i < 2 ^ i := Nat.lt_two_pow_self
      have b : 1 * 2 ^ i ≤ S * 2 ^ i := Nat.mul_le_mul_right _ hS
      omega
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [sum_image fun i _ j _ h => Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left hS h)]
    have h4 : ∀ n : ℕ, ∑ i ∈ range n, (1 / ((S * 2 ^ i : ℕ) : ℝ)) = (2 - 2 / 2 ^ n) / S := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
    rw [h4]
    exact div_le_div_of_nonneg_right (by have : (0 : ℝ) < 2 / 2 ^ (M+1) := by positivity
                                         linarith) hS0.le
  rw [Nat.cast_sum]
  calc _ ≤ ∑ D ∈ (scales S M).filter (2 * S ≤ ·), (2 * M * Q : ℝ) * (1 / D) := sum_le_sum h1
    _ = (2 * M * Q : ℝ) * ∑ D ∈ (scales S M).filter (2 * S ≤ ·), (1 / (D : ℝ)) := by rw [mul_sum]
    _ ≤ (2 * M * Q : ℝ) * (2 / S) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- "`∑_D ∑_{q} ∑_W m_W/D ≤ 2MQ ∑_{i≥0} 1/(S 2^i) ≤ 4MQ/S`": the number `r` of all pivots of a copy. -/
theorem card_allPiv {Q S M Y : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) {P0 : Finset (ℕ × ℕ)} (hP : IsPts M Y P0) (χ : Fin Q → ℕ) :
    (#(allPiv S M Y P0 χ) : ℝ) ≤ 4 * M * Q / S := by
  refine le_trans ?_ (sum_layers hS hY hP χ)
  exact_mod_cast card_biUnion_le.trans (sum_le_sum fun D _ => card_biUnion_le.trans (sum_le_sum fun W _ => card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le)))

/-- The cap for the rounds of the walk: at most `4MQ/S + M/(400 S) + 2`. So the walk has `O(M/S)` rounds, up to the factor `Q`. -/
theorem cap_le {Q : ℕ} {C : View Q} (hC : IsView C) : (cap C : ℝ) ≤ 4 * C.M * Q / C.S + C.M / (400 * C.S) + 2 := by
  have h1 := card_allPiv hC.hS hC.hY hC.P0 C.χ
  have h2 := (lem_windows hC.hS hC.hY hC.P0 (D := C.S) ⟨0, by simp, hC.hSM⟩).2.1.1
  have h3 : ((C.M / (400 * C.S) : ℕ) : ℝ) ≤ C.M / (400 * C.S) := by
    have := Nat.cast_div_le (α := ℝ) (m := C.M) (n := 400 * C.S); push_cast at this; exact this
  have h4 : (#(windows C.M C.Y C.P0 C.S) : ℝ) ≤ 1 + (C.M / (400 * C.S) : ℕ) := by exact_mod_cast h2
  unfold cap; push_cast; linarith

end RangeLIS.PaperText.Cube
