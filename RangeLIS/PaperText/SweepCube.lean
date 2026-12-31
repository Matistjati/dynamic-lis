import RangeLIS.PaperText.SweepGrow
import RangeLIS.PaperText.YGapList

/-!
# Theorem 1.1 of paper 1 with every single insertion and deletion

**Paper 1, cor:single for cor:indel (b)**, for Theorem 1.1 of paper 1: **`thm_cube_single`**.  It is `thm_cube_list` (`YGapList.lean`) with one bound for every operation.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit)
open RangeLIS.PaperText.Cube.GapList (arrOf listAt IsAdvL)

namespace Sweep.Whole

/-- `5 constE K C` times the power of the logarithm is at least `10`. -/
theorem const_ten {n : ℕ} (hn : 2 ≤ n) (U C : ℕ) (K : ℝ) : 10 ≤ 5 * Gap.constE K C * Real.log (n + U) ^ C := by
  obtain ⟨-, -, k1, -⟩ := Gap.logs hn U
  have k2 := pow_le_pow_left₀ Gap.log_two_pos.le k1 C
  have k3 : 0 < Real.log 2 ^ C := pow_pos Gap.log_two_pos C
  have k6 : 0 ≤ |K| * 2 ^ (C + 2) := by positivity
  have k4 : 2 * (Real.log 2 ^ C)⁻¹ ≤ Gap.constE K C := by unfold Gap.constE; have := abs_nonneg K; linarith
  have k5 : 2 ≤ Gap.constE K C * Real.log (n + U) ^ C := by
    calc (2 : ℝ) = 2 * (Real.log 2 ^ C)⁻¹ * Real.log 2 ^ C := by field_simp
      _ ≤ _ := mul_le_mul k4 k2 k3.le (by have := Gap.constE_ge K C; have := abs_nonneg K; linarith)
  linarith

/-- **What the old program does for one outcome `ω` of the random bits, said of lists.** -/
theorem goodR {n U Q C t : ℕ} (hn : 2 ≤ n) {K : ℝ} {xs : List (Option ℤ)} (hx : xs.length ≤ n) (hU : ∀ v, some v ∈ xs → |v| ≤ U) {adv : List ℕ → Edit} (hadv : IsAdvL U adv)
    {ω : Coins (Gap.par (sizeW n) U).M Q} (h : let A := Gap.front U (arrOf (cellsOf (layR n xs).val.1)); let av := Gap.advB U (advR (layR n xs).val.1 adv)
      let pre := Whole.cubePreW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q ω (Gap.frontS U (sizeW n) (layR n xs).val.2).val
      let run := Whole.cubeRunW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q pre.val av
      (∀ i < t * sizeW n, (run (t * sizeW n)).val.2[i]? = some (lisArr (sizeW n + 1) (arrAt A av (run (t * sizeW n)).val.2 (i+1)))) ∧
      (pre.cost : ℝ) ≤ K * ((sizeW n + 1 : ℕ) : ℝ) * Real.log (((sizeW n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C ∧
      ∀ i < t * sizeW n, ((Whole.cubeAssignW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q pre.val.1 (av (run i).val.2) (run i).val.1).cost : ℝ) ≤
        K * (((sizeW n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((sizeW n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C) :
    let pre := preR n partsT U Q ω xs
    let assign := Whole.cubeAssignW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q pre.val.1
    let reports := (runR U assign pre.val.2 adv t).val.2
    (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (listAt n xs adv reports (i+1))))) ∧
    (pre.cost : ℝ) ≤ constT (5 * Gap.constE K C) C * n * Real.log (n + U) ^ (C + 7) ∧
    ∀ i < t, (ct U assign pre.val.2 adv i : ℝ) ≤ constT (5 * Gap.constE K C) C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (C + 7) := by
  have hK := Gap.constE_ge K C
  have hK0 : 0 ≤ 5 * Gap.constE K C := by have := abs_nonneg K; linarith
  have hN1 := le_sizeW n
  have hN : 2 ≤ sizeW n := by omega
  obtain ⟨-, -, m3⟩ := Gap.five_le hN U K C
  obtain ⟨g0, ga, gt⟩ := layR_spec (n := n) U hx
  set G0 := (layR n xs).val.1
  obtain ⟨f1, f2, -⟩ := Gap.frontS_spec (U := U) ga
  obtain ⟨g1, g2, g3⟩ := h
  have hn1 : (2 : ℝ) ≤ sizeW n := by exact_mod_cast hN
  set T := Whole.cubePreW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q ω (Gap.frontS U (sizeW n) (layR n xs).val.2).val with hT
  have q : (preR n partsT U Q ω xs).val = (T.val.1, G0, T.val.2) := by simp only [preR, Gap.preW, val_bind, val_pure]; rfl
  have c : (preR n partsT U Q ω xs).cost = (layR n xs).cost + (sizeW n + 2 + T.cost) := by
    simp only [preR, Gap.preW, cost_bind, cost_pure, val_bind, f2]; rfl
  simp only [Gap.runW_runL] at g1 g3
  intro pre assign reports
  have hp : pre.val = (T.val.1, G0, T.val.2) := q
  have ha : assign = Whole.cubeAssignW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q T.val.1 := by change Whole.cubeAssignW _ _ _ Q pre.val.1 = _; rw [hp]
  have hr : reports = (runR U assign (G0, T.val.2) adv t).val.2 := by change (runR U assign pre.val.2 adv t).val.2 = _; rw [hp]
  rw [hr, hp, ha]
  set X : ℝ := K * (((sizeW n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((sizeW n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C with hX
  have b1 := Gap.growth_one hN U C (le_of_eq hX)
  refine ⟨reports_list g0 hU hadv g1, ?_, ?_⟩
  · have b2 := (Gap.growth hN U C (m := (sizeW n : ℝ)) (Nat.cast_nonneg _) (by push_cast; linarith) (z := ((sizeW n + 2 : ℕ) : ℝ)) (by push_cast; linarith) g2).trans (m3 _ (by linarith))
    have b3 := const_ten hn U C K
    have gt' : ((layR n xs).cost : ℝ) ≤ 2300 * (lg n : ℝ) ^ 3 * (n + 1) + 11 * sizeW n + 3 := by exact_mod_cast gt
    have b4 := grow_prep (y := (layR n xs).cost) hn U C hK0 (by linarith) (by
      have : 0 ≤ (lg n : ℝ) ^ 3 * (n + 1) := by positivity
      linarith) b2
    have b5 : (pre.cost : ℝ) ≤ (T.cost : ℝ) + ((sizeW n + 2 : ℕ) : ℝ) + (layR n xs).cost := by
      have : pre.cost ≤ T.cost + (sizeW n + 2) + (layR n xs).cost := by change (preR n partsT U Q ω xs).cost ≤ _; rw [c]; omega
      exact_mod_cast this
    exact b5.trans b4
  · intro i hi
    have hX0 : 0 ≤ X := (Nat.cast_nonneg _).trans (g3 0 (Nat.mul_pos (by omega) (by omega)))
    have hf := Nat.floor_le hX0
    have hj : ∀ j < t * sizeW n, Gap.tm (Whole.cubeAssignW partsT (Gap.par (sizeW n) U) (Gap.par_one (sizeW n) U) Q T.val.1) T.val.2 (Gap.advB U (advR G0 adv)) j ≤ ⌊X⌋₊ := fun j hj => Nat.le_floor (g3 j hj)
    have o := grow_ops hn U C hK0 (z := X + 5) (by linarith) b1
    have := ct_le g0 hU hadv hj hi
    refine le_trans (Nat.cast_le.2 this) (le_trans ?_ o)
    push_cast
    gcongr

end Sweep.Whole

/-- **cor:single for Theorem 1.1 of paper 1**: as `thm_cube_list`, for lists that never have more than `n` places, with insertions, deletions, assignments and operations that empty a place.  The adversary chooses every operation from the reports so far.  With probability at least `1 - n^{-B₀}`, for `t ≤ n^{B₀}` operations:

* all `t` reports are right: `lis` of the values of the list, in order (`RangeLIS/Spec.lean`, brute force);
* preprocessing takes at most `K n log^C(n+U)` steps;
* **every single operation**, insertions and deletions included, takes at most `K n^{1/3} log^C(n+U)` steps, with its report.

The structure below is the one of `thm_cube_text` for `B₀ + 1`; an operation is never more than `sizeW n` assignments (`editT_spec`). -/
theorem thm_cube_single : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par (Sweep.sizeW n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par (Sweep.sizeW n) U).M Q =>
        let pre := Sweep.Whole.preR n partsT U Q ω xs
        let assign := Whole.cubeAssignW partsT (Gap.par (Sweep.sizeW n) U) (Gap.par_one (Sweep.sizeW n) U) Q pre.val.1
        let reports := (Sweep.Whole.runR U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ i < t, (Sweep.Whole.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C := by
  obtain ⟨C, h⟩ := thm_cube_text
  refine ⟨C + 7, fun B0 hB => ?_⟩
  obtain ⟨K, h⟩ := h (B0 + 1) (by linarith)
  have hK := Gap.constE_ge K C
  have hK0 : 0 ≤ 5 * Gap.constE K C := by have := abs_nonneg K; linarith
  refine ⟨Sweep.Whole.constT (5 * Gap.constE K C) C, fun n U hn => ?_⟩
  have hN : 2 ≤ Sweep.sizeW n := by have := Sweep.le_sizeW n; omega
  obtain ⟨Q, q1, q2, h⟩ := h (Sweep.sizeW n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hN C q1 q2
  obtain ⟨m1, m2, -⟩ := Gap.five_le hN U K C
  obtain ⟨q1, q2⟩ := Sweep.Whole.grow_bits hn C hK0 (q1.trans m1) (q2.trans m2)
  refine ⟨Q, q1, q2, fun xs hx hU adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := Sweep.Whole.horizon_list hn hB ht
  obtain ⟨g0, ga, -⟩ := Sweep.Whole.layR_spec (n := n) U hx
  have hA := Sweep.Whole.start_small (U := U) g0 hU
  have ok := Sweep.Whole.advR_ok g0 hU hadv
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ga
  refine t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advB_ok ok) (t * Sweep.sizeW n) t1).trans (Pr_mono fun ω hω => ?_))
  exact Sweep.Whole.goodR hn hx hU hadv ⟨hω.1.2, hω.2.1, hω.2.2.1⟩

end RangeLIS.PaperText
