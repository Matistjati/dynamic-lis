import RangeLIS.PaperText.DScores

/-!
# The prices of the scores with the parameters of `thm:cube-amortised`

`S = max(2,⌈n^{1/3}⌉)` and `M = S²`.  "`Õ(1)`" for one value, "`Õ(S+M/S) = Õ(n^{1/3})`" for one change: `score_prices`.  The final theorem, with
`theScores`, `theBuild` and a program for the rest of `Build`, is in the files `C*.lean`.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps DynLIS.CubeOuter

namespace Cube

/-- The price `τ` of one value of the scores and of one operation of a search tree in a block: `Õ(1)`. -/
noncomputable def textCost (M Y : ℕ) : ℕ := (score_price.choose.c + 14) * lg (M + Y) ^ (score_price.choose.e + 1)

theorem textCost_ge (M Y : ℕ) : scoreCost M Y ≤ textCost M Y ∧ dictCost Y ≤ textCost M Y := by
  unfold scoreCost textCost
  generalize score_price.choose.c = c
  generalize score_price.choose.e = e
  have L1 : 1 ≤ lg (M + Y) := Nat.succ_pos _
  constructor
  · exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right L1 (Nat.le_succ _))
  · have h1 : Nat.log 2 (Y + 3) ≤ lg (M + Y) := by
      unfold lg
      calc Nat.log 2 (Y + 3) ≤ Nat.log 2 ((M + Y + 2) * 2) := Nat.log_mono_right (by omega)
        _ = _ := Nat.log_mul_base (by norm_num) (by omega)
    have h2 : lg (M + Y) ^ 1 ≤ lg (M + Y) ^ (e + 1) := Nat.pow_le_pow_right L1 (by omega)
    have h3 := Nat.mul_le_mul_right (lg (M + Y) ^ (e + 1)) (show 14 ≤ c + 14 by omega)
    unfold dictCost
    rw [pow_one] at h2
    omega

/-- "`Õ(S+M/S) = Õ(n^{1/3})`": one change of the scores of a layer costs at most `5τS`, since `M = S²` and `r D ≤ M`. -/
theorem layer_price {S D r τ : ℕ} (hS : 1 ≤ S) (hD : IsScale S (S ^ 2) D) (h2 : 2 * S ≤ D) (hr : r * D ≤ S ^ 2) : τ * (S + (r + 1) * (1 + D / S)) ≤ 5 * τ * S := by
  obtain ⟨i, rfl, hi⟩ := hD
  rw [Nat.mul_div_cancel_left _ hS]
  have h3 : 2 ^ i ≤ S := by rw [pow_two] at hi; exact Nat.le_of_mul_le_mul_left hi hS
  have h4 : r * 2 ^ i ≤ S := by
    refine Nat.le_of_mul_le_mul_left (?_ : S * (r * 2 ^ i) ≤ S * S) hS
    calc S * (r * 2 ^ i) = r * (S * 2 ^ i) := by ring
      _ ≤ S * S := by rw [← pow_two]; exact hr
  have h5 : r * 1 ≤ r * 2 ^ i := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have e : S + (r + 1) * (1 + 2 ^ i) = S + r * 2 ^ i + r + 2 ^ i + 1 := by ring
  calc τ * (S + (r + 1) * (1 + 2 ^ i)) ≤ τ * (5 * S) := Nat.mul_le_mul_left _ (by omega)
    _ = 5 * τ * S := by ring

/-- `τ` is a power of `log(n+U)`. -/
theorem textCost_le : ∃ D : ℝ, ∃ C : ℕ, 0 ≤ D ∧ ∀ n U : ℕ, 2 ≤ n → (textCost (cubePar n U).M (cubePar n U).Y : ℝ) ≤ D * Real.log (n + U) ^ C := by
  refine ⟨(score_price.choose.c + 14 : ℕ) * 21 ^ (score_price.choose.e + 1), score_price.choose.e + 1, by positivity, fun n U hn => ?_⟩
  unfold textCost
  generalize score_price.choose.c = c
  generalize score_price.choose.e = e
  have hl := logs_le (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log (n + U) := by
    have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n + U by linarith); linarith
  have h1 : lg ((cubePar n U).M + (cubePar n U).Y) ≤ lgY (cubePar n U).Y + (Nat.log 2 (cubePar n U).M + 1) + 3 := by
    generalize (cubePar n U).M = M
    generalize (cubePar n U).Y = Y
    have a1 : Y + 1 < 2 ^ lgY Y := Nat.lt_pow_succ_log_self (by norm_num) _
    have a2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    unfold lg
    generalize lgY Y = a at *
    generalize Nat.log 2 M + 1 = b at *
    have a3 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a4 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a5 : 2 ^ (a + b + 2) = 4 * 2 ^ (a + b) := by rw [pow_add]; ring
    have : Nat.log 2 (M + Y + 2) < a + b + 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega
  have h2 : (lg ((cubePar n U).M + (cubePar n U).Y) : ℝ) ≤ 21 * Real.log (n + U) := by
    have : (lg ((cubePar n U).M + (cubePar n U).Y) : ℝ) ≤ (lgY (cubePar n U).Y : ℝ) + ((Nat.log 2 (cubePar n U).M : ℝ) + 1) + 3 := by exact_mod_cast h1
    linarith
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _) (Nat.cast_nonneg _)

/-- **The prices of `theScores` in the text's program.**  One `τ` for a value and for an operation of a search tree, and one bound `B` for every
change of the scores: "(F1)" `Õ(S)`, and "(F2)" `Õ(S+(r+1)(1+D/S))` for `r` pivots in a window of scale `D ≥ 2S` with `rD ≤ M`. -/
theorem score_prices : ∃ (D : ℝ) (C : ℕ), 0 ≤ D ∧ ∀ n U : ℕ, 2 ≤ n → let c := cubePar n U
    let τ := max (dictCost c.Y) (scoreCost c.M c.Y)
    let B := 5 * τ * c.S
    (τ : ℝ) ≤ D * Real.log (n + U) ^ C ∧ (B : ℝ) ≤ D * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C ∧ τ * c.S ≤ B ∧
      ∀ E r, IsScale c.S c.M E → 2 * c.S ≤ E → r * E ≤ c.M → τ * (c.S + (r + 1) * (1 + E / c.S)) ≤ B := by
  obtain ⟨D, C, hD, h⟩ := textCost_le
  refine ⟨10 * D, C, by positivity, fun n U hn => ?_⟩
  intro c τ B
  obtain ⟨S2, -, S3, x1⟩ := cubePar_S (U := U) hn
  obtain ⟨g1, g2⟩ := textCost_ge c.M c.Y
  have hτ : (τ : ℝ) ≤ D * Real.log (n + U) ^ C := le_trans (by exact_mod_cast max_le g2 g1) (h n U hn)
  have hS : 1 ≤ c.S := le_trans (by norm_num) S2
  have z : 0 ≤ D * Real.log (n + U) ^ C := (Nat.cast_nonneg _).trans hτ
  refine ⟨?_, ?_, ?_, fun E r hE h2 hr => layer_price hS hE h2 hr⟩
  · calc (τ : ℝ) ≤ 1 * (D * Real.log (n + U) ^ C) := by rw [one_mul]; exact hτ
      _ ≤ 10 * (D * Real.log (n + U) ^ C) := mul_le_mul_of_nonneg_right (by norm_num) z
      _ = _ := by ring
  · have e : (B : ℝ) = 5 * τ * c.S := by simp only [B]; push_cast; ring
    rw [e]
    calc 5 * (τ : ℝ) * c.S ≤ 5 * (D * Real.log (n + U) ^ C) * (2 * (n : ℝ) ^ (1/3 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ (by norm_num)) S3 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))

end Cube

end RangeLIS.PaperText
