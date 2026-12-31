import RangeLIS.PaperText.YGapRun

/-! # Theorem 1.1 of paper 1 and `thm:cube-amortised` when an assignment may empty a position -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps

/-- What the old program does for one outcome `ω` of the random bits (the reports, preprocessing, every single assignment), said of the new one. -/
theorem Cube.Gap.goodW {n U Q C t : ℕ} (hn : 2 ≤ n) {A : Arr} (hA : Small n U A) {a : Array (Option ℤ)} (ha : Cells (cubePar n U) A a) {adv : List ℕ → ℕ × Option ℤ} (hadv : IsAdvE n U adv) {K : ℝ}
    {ω : Coins (Gap.par n U).M Q} (h : let pre := Whole.cubePreW partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val
      let run := Whole.cubeRunW partsT (Gap.par n U) (Gap.par_one n U) Q pre.val (Gap.advF U adv)
      ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr (n + 1) (arrAt (Gap.front U A) (Gap.advF U adv) (run t).val.2 (i+1)))) ∧
      (pre.cost : ℝ) ≤ K * ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C ∧
      ∀ i < t, ((Whole.cubeAssignW partsT (Gap.par n U) (Gap.par_one n U) Q pre.val.1 (Gap.advF U adv (run i).val.2) (run i).val.1).cost : ℝ) ≤
        K * (((n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C) :
    let pre := Gap.preW partsT n U Q ω a
    let run := Gap.runW partsT n U Q pre.val adv
    ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAtE A adv (run t).val.2 (i+1)))) ∧
    (pre.cost : ℝ) ≤ Gap.constE K C * n * Real.log (n + U) ^ C ∧
    ∀ i < t, ((Gap.assignW partsT n U Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ Gap.constE K C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C := by
  obtain ⟨g1, g2, g3⟩ := h
  obtain ⟨f1, f2, -⟩ := Gap.frontS_spec (U := U) ha
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨c1, c2⟩ := Gap.cbrt hn
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [Gap.runW_eq]; exact Gap.reports_front hA hadv g1
  · have e : ((Gap.preW partsT n U Q ω a).cost : ℝ) = ((Whole.cubePreW partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).cost : ℝ) + ((n + 2 : ℕ) : ℝ) := by
      rw [Gap.preW, cost_bind, f2]; push_cast; ring
    change ((Gap.preW partsT n U Q ω a).cost : ℝ) ≤ _
    rw [e]
    exact Gap.growth hn U C (Nat.cast_nonneg _) (by push_cast; linarith) (by push_cast; linarith) g2
  · rw [(Gap.assignW_eq partsT n U Q _ _ _).2, Gap.runW_eq, Nat.cast_add]
    exact Gap.growth hn U C (by positivity) c2 (by rw [Nat.cast_one]; linarith) (g3 i hi)

/-- **Theorem 1.1 of paper 1, with assignments that empty a position**: the statement of `thm_cube_text`, for assignments `A[h] := y` with an integer `y` or `y = none`.

**The array may have empty positions at the start, too**: `Small` and `Cells` allow `A h = none`. Then the stored array `a` has `none` in this cell, and the new array has `⊥` there. So a position can be empty at the start, be filled, be emptied and be filled
again, and each of these assignments has the bound for a single assignment. -/
theorem thm_cube_empty : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdvE n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par n U).M Q =>
        let pre := Gap.preW partsT n U Q ω a
        let run := Gap.runW partsT n U Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAtE A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ i < t, ((Gap.assignW partsT n U Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C := by
  obtain ⟨C, h⟩ := thm_cube_text
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨K, h⟩ := h B0 hB
  refine ⟨Gap.constE K C, fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := h (n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hn C q1 q2
  refine ⟨Q, q1, q2, fun A hA a ha adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := Gap.horizon hn hB ht
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ha
  exact t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advF_ok hadv) t t1).trans (Pr_mono fun ω hω => Gap.goodW hn hA ha hadv ⟨hω.1, hω.2.1, hω.2.2.1⟩))

/-- **`thm:cube-amortised`, with assignments that empty a position**: the statement of `thm_cube_amortised_text`. The array may have empty positions at the start, too, as in `thm_cube_empty`. -/
theorem thm_cube_amortised_empty : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdvE n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par n U).M Q =>
        let pre := Gap.pre partsT n U Q ω a
        let run := Gap.run partsT n U Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAtE A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ t' ≤ t, ((run t').cost : ℝ) ≤ t' * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) := by
  obtain ⟨C, h⟩ := thm_cube_amortised_text
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨K, h⟩ := h B0 hB
  refine ⟨Gap.constE K C, fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := h (n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hn C q1 q2
  refine ⟨Q, q1, q2, fun A hA a ha adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := Gap.horizon hn hB ht
  obtain ⟨f1, f2, -⟩ := Gap.frontS_spec (U := U) ha
  refine t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advF_ok hadv) t t1).trans (Pr_mono fun ω hω => ?_))
  obtain ⟨g1, g2, g3⟩ := hω
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨c1, c2⟩ := Gap.cbrt hn
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [(Gap.run_eq partsT n U Q _ adv t).1]; exact Gap.reports_front hA hadv g1
  · have e : ((Gap.pre partsT n U Q ω a).cost : ℝ) = ((Whole.cubePre partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).cost : ℝ) + ((n + 2 : ℕ) : ℝ) := by
      rw [Gap.pre, cost_bind, f2]; push_cast; ring
    change ((Gap.pre partsT n U Q ω a).cost : ℝ) ≤ _
    rw [e]
    exact Gap.growth hn U C (Nat.cast_nonneg _) (by push_cast; linarith) (by push_cast; linarith) g2
  · rw [(Gap.run_eq partsT n U Q _ adv i).2, Nat.cast_add]
    have g := Gap.growth hn U C (by positivity) c2 (show (1 : ℝ) ≤ 2 * (n : ℝ) ^ (1/3 : ℝ) by linarith) (le_refl (K * (((n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C))
    have := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) i)
    refine le_trans ?_ this
    rw [mul_add, mul_one]
    exact add_le_add_left (g3 i hi).1 _

end RangeLIS.PaperText
