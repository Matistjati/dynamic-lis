import RangeLIS.PaperText.YGapSim
import RangeLIS.PaperText.YGap

/-!
# Theorem 1.1 of paper 1 and `thm:cube-amortised` for operations that change several positions and report once

An operation is a list of at most `n` pairs `(h, y)`: the positions `h`, in this order, get the contents `y`, an integer or `none` (empty). Only the length after the last one is reported, and the adversary chooses the next operation from the reports.
Emptying positions and an array with empty positions at the start are allowed, as in `YGap.lean`, whose programs are used without a change.

`thm_cube_ops`: **every single** operation with `m` pairs takes at most `(m+1)` times the bound of one assignment. `thm_cube_amortised_ops`: this for the first `t'` operations together.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps

namespace Cube.Gap

variable (P : Whole.Parts) (n U Q : ℕ)

/-! ## The programs -/

/-- **One operation** with its report; Theorem 1.1 of paper 1. The preprocessing is `preW`. -/
noncomputable def opW (x : Array ℕ) (ms : List (ℕ × Option ℤ)) (T : WSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U))) :
    Steps (WSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U)) × ℕ) := opS U (Whole.cubeAssignW P (par n U) (par_one n U) Q x) ms T

/-- **The run** of the operations of the adversary; Theorem 1.1 of paper 1. -/
noncomputable def opsW (T : Whole.CubeStateW P (par n U) (par_one n U) Q) (adv : List ℕ → List (ℕ × Option ℤ)) :
    ℕ → Steps (WSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U)) × List ℕ) := runO U (Whole.cubeAssignW P (par n U) (par_one n U) Q T.1) T.2 adv

/-- **The run** of the operations of the adversary; `thm:cube-amortised`. The preprocessing is `pre`. -/
noncomputable def ops (T : Whole.CubeState P (par n U) (par_one n U) Q) (adv : List ℕ → List (ℕ × Option ℤ)) :
    ℕ → Steps (TSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U)) × List ℕ) := runO U (Whole.cubeAssign P (par n U) (par_one n U) Q T.1) T.2 adv

/-! ## They run the old programs -/

theorem runW_runL (T : Whole.CubeStateW P (par n U) (par_one n U) Q) (av : List ℕ → ℕ × ℤ) : ∀ i,
    Whole.cubeRunW P (par n U) (par_one n U) Q T av i = runL (Whole.cubeAssignW P (par n U) (par_one n U) Q T.1) T.2 av i
  | 0 => rfl
  | i+1 => by rw [Whole.cubeRunW_succ, runW_runL T av i, runL]

theorem run_runL (T : Whole.CubeState P (par n U) (par_one n U) Q) (av : List ℕ → ℕ × ℤ) : ∀ i,
    Whole.cubeRun P (par n U) (par_one n U) Q T av i = runL (Whole.cubeAssign P (par n U) (par_one n U) Q T.1) T.2 av i
  | 0 => Whole.cubeRun_zero P (par n U) (par_one n U) Q T av
  | i+1 => by rw [Whole.cubeRun_succ, run_runL T av i, runL]

variable {n U}

/-- The number of assignments in `i` operations: at most one more than the pairs, for each. -/
theorem num_le (adv : List ℕ → List (ℕ × Option ℤ)) (R : List ℕ) (i : ℕ) : num U adv R i ≤ ∑ j ∈ range i, ((adv (R.take j)).length + 1) := sum_le_sum fun _ _ => (inner_pos _).2

/-- At most `n` for each operation. -/
theorem num_le_mul (hn : 1 ≤ n) {adv : List ℕ → List (ℕ × Option ℤ)} (h : IsAdvB n U adv) (R : List ℕ) (i : ℕ) : num U adv R i ≤ i * n := by
  have := sum_le_card_nsmul (range i) (fun j => (inner U (adv (R.take j))).length) n fun j _ => by
    have := (h (R.take j)).1
    unfold inner
    split_ifs
    · exact hn
    · rwa [List.length_map]
  rwa [card_range, smul_eq_mul] at this

/-- So `t` operations are at most `t n ≤ (n+1)^(B₀+1)` assignments. -/
theorem horizon_ops (hn : 2 ≤ n) {B0 : ℝ} (hB : 1 ≤ B0) {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ B0) :
    ((t * n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (B0 + 1) ∧ 1 - (n : ℝ) ^ (-B0) ≤ 1 - ((n + 1 : ℕ) : ℝ) ^ (-(B0 + 1)) := by
  have h2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have a : ((t * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (B0 + 1) := by
    rw [Real.rpow_add h2, Real.rpow_one, Nat.cast_mul]; exact mul_le_mul_of_nonneg_right ht h2.le
  obtain ⟨a1, a2⟩ := horizon hn (B0 := B0 + 1) (by linarith) a
  refine ⟨a1, le_trans ?_ a2⟩
  exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) 1

/-- `growth` for one assignment and 5 steps more. -/
theorem growth_one (hn : 2 ≤ n) (U C : ℕ) {K x : ℝ} (hx : x ≤ K * (((n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C) :
    x + 5 ≤ 5 * constE K C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C := by
  obtain ⟨c1, c2⟩ := cbrt hn
  have g := growth hn U C (z := 1) (by positivity) c2 (by linarith) hx
  have g0 := growth hn U C (K := 0) (z := 1) (x := 0) (m := (n : ℝ) ^ (1/3 : ℝ)) (m' := 0) le_rfl (by linarith) (by linarith) (by simp)
  have : constE 0 C ≤ constE K C := by
    have : 0 ≤ |K| * 2 ^ (C + 2) := by positivity
    unfold constE; rw [abs_zero, zero_mul]; linarith
  have hL : 0 ≤ Real.log (n + U) ^ C := by obtain ⟨-, -, h, -⟩ := logs hn U; have := log_two_pos; exact pow_nonneg (by linarith) C
  have g1 : constE 0 C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C ≤ constE K C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C := by gcongr
  linarith

/-- From one assignment to one operation, or to several: `N ≤ m` assignments, each at most `x` steps, and `5` more for each. -/
theorem growth_sum {x y : ℝ} (hx : 0 ≤ x) (h : x + 5 ≤ y) {N m c : ℕ} (hN : N ≤ m) (hc : c ≤ N * (⌊x⌋₊ + 5)) : (c : ℝ) ≤ m * y := by
  have h1 : (c : ℝ) ≤ N * ((⌊x⌋₊ : ℝ) + 5) := by exact_mod_cast hc
  have h2 := Nat.floor_le hx
  have h3 : (N : ℝ) ≤ m := by exact_mod_cast hN
  exact h1.trans (mul_le_mul h3 (by linarith) (by positivity) (Nat.cast_nonneg m))

/-- The larger constant. -/
theorem five_le (hn : 2 ≤ n) (U : ℕ) (K : ℝ) (C : ℕ) : constE K C * Real.log n ^ 2 ≤ 5 * constE K C * Real.log n ^ 2 ∧ constE K C * Real.log n ≤ 5 * constE K C * Real.log n ∧
    ∀ m : ℝ, 0 ≤ m → constE K C * m * Real.log (n + U) ^ C ≤ 5 * constE K C * m * Real.log (n + U) ^ C := by
  obtain ⟨h1, -, h2, -⟩ := logs hn U
  have h0 := log_two_pos
  have h3 : 0 ≤ Real.log n := by linarith
  have h4 : 0 ≤ Real.log (n + U) := by linarith
  have h5 : 0 ≤ constE K C := by have := constE_ge K C; have := abs_nonneg K; linarith
  have h6 : constE K C ≤ 5 * constE K C := by linarith
  exact ⟨by gcongr, by gcongr, fun m hm => by gcongr⟩

end Cube.Gap

/-! ## The theorems -/

/-- **Theorem 1.1 of paper 1 for operations that change several positions**: with probability at least `1 - n^{-B₀}` the first `t ≤ n^{B₀}` reports are right, preprocessing takes `K n log^C(n+U)` steps, and **every single** operation takes at most `(m+1) K n^{1/3} log^C(n+U)` steps, `m`
the number of its pairs. -/
theorem thm_cube_ops : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdvB n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par n U).M Q =>
        let pre := Gap.preW partsT n U Q ω a
        let run := Gap.opsW partsT n U Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAtB A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ i < t, ((Gap.opW partsT n U Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ ((adv (run i).val.2).length + 1) * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) := by
  obtain ⟨C, h⟩ := thm_cube_text
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨K, h⟩ := h (B0 + 1) (by linarith)
  refine ⟨5 * Gap.constE K C, fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := h (n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hn C q1 q2
  obtain ⟨m1, m2, m3⟩ := Gap.five_le hn U K C
  refine ⟨Q, q1.trans m1, q2.trans m2, fun A hA a ha adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := Gap.horizon_ops hn hB ht
  obtain ⟨f1, f2, -⟩ := Gap.frontS_spec (U := U) ha
  refine t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advB_ok hadv) (t * n) t1).trans (Pr_mono fun ω hω => ?_))
  obtain ⟨⟨-, g1⟩, g2, g3, -⟩ := hω
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : Gap.preW partsT n U Q ω a = (do let b ← Gap.frontS U n a; Whole.cubePreW partsT (Gap.par n U) (Gap.par_one n U) Q ω b) := rfl
  have p : (Gap.preW partsT n U Q ω a).val = (Whole.cubePreW partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).val := by rw [e, val_bind]
  intro pre run
  have hp : pre.val = _ := p
  rw [← hp] at g1 g3
  simp only [Gap.runW_runL] at g1 g3
  have hnum : ∀ i ≤ t, Gap.num U adv (run i).val.2 i ≤ t * n := fun i hi => (Gap.num_le_mul (by omega) hadv _ i).trans (Nat.mul_le_mul_right n hi)
  refine ⟨⟨(Gap.sim t).len, (Gap.reports_ops hA hadv g1 t (hnum t le_rfl)).2⟩, ?_, fun i hi => ?_⟩
  · have c : (pre.cost : ℝ) = ((Whole.cubePreW partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).cost : ℝ) + ((n + 2 : ℕ) : ℝ) := by
      change ((Gap.preW partsT n U Q ω a).cost : ℝ) = _
      rw [e, cost_bind, f2]; push_cast; ring
    rw [c]
    exact (Gap.growth hn U C (Nat.cast_nonneg _) (by push_cast; linarith) (by push_cast; linarith) g2).trans (m3 _ (by linarith))
  · have hs := Gap.sim (B := Whole.cubeAssignW partsT (Gap.par n U) (Gap.par_one n U) Q pre.val.1) (T0 := pre.val.2) (U := U) (adv := adv) i
    have hN := hnum (i+1) hi
    have hN' : Gap.num U adv (run i).val.2 i + (Gap.inner U (adv (run i).val.2)).length ≤ t * n := (Gap.num_succ hs).symm.trans_le hN
    set X : ℝ := K * (((n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C with hX
    have hX0 : 0 ≤ X := (Nat.cast_nonneg _).trans (g3 0 (Nat.mul_pos (by omega) (by omega)))
    have := Gap.growth_sum hX0 (Gap.growth_one hn U C (le_of_eq hX)) (Gap.inner_pos (U := U) (adv (run i).val.2)).2
      (Gap.opS_cost (X := ⌊X⌋₊) fun j hj => Nat.le_floor (g3 j (hj.trans_le hN')))
    rw [Nat.cast_add, Nat.cast_one] at this
    exact this

/-- **`thm:cube-amortised` for operations that change several positions**: as `thm_cube_ops`, but the time is bounded for the first `t'` operations together, for every `t' ≤ t`: at most the sum of `(m+1) K n^{1/3} log^C(n+U)` over these operations. -/
theorem thm_cube_amortised_ops : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdvB n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par n U).M Q =>
        let pre := Gap.pre partsT n U Q ω a
        let run := Gap.ops partsT n U Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAtB A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ t' ≤ t, ((run t').cost : ℝ) ≤ (∑ i ∈ range t', ((adv ((run t').val.2.take i)).length + 1) : ℕ) * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) := by
  obtain ⟨C, h⟩ := thm_cube_amortised_text
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨K, h⟩ := h (B0 + 1) (by linarith)
  refine ⟨5 * Gap.constE K C, fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := h (n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hn C q1 q2
  obtain ⟨m1, m2, m3⟩ := Gap.five_le hn U K C
  refine ⟨Q, q1.trans m1, q2.trans m2, fun A hA a ha adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := Gap.horizon_ops hn hB ht
  obtain ⟨f1, f2, -⟩ := Gap.frontS_spec (U := U) ha
  refine t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advB_ok hadv) (t * n) t1).trans (Pr_mono fun ω hω => ?_))
  obtain ⟨⟨-, g1⟩, g2, g3⟩ := hω
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : Gap.pre partsT n U Q ω a = (do let b ← Gap.frontS U n a; Whole.cubePre partsT (Gap.par n U) (Gap.par_one n U) Q ω b) := rfl
  have p : (Gap.pre partsT n U Q ω a).val = (Whole.cubePre partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).val := by rw [e, val_bind]
  intro pre run
  have hp : pre.val = _ := p
  rw [← hp] at g1 g3
  simp only [Gap.run_runL] at g1 g3
  have hnum : ∀ i ≤ t, Gap.num U adv (run i).val.2 i ≤ t * n := fun i hi => (Gap.num_le_mul (by omega) hadv _ i).trans (Nat.mul_le_mul_right n hi)
  refine ⟨⟨(Gap.sim t).len, (Gap.reports_ops hA hadv g1 t (hnum t le_rfl)).2⟩, ?_, fun i hi => ?_⟩
  · have c : (pre.cost : ℝ) = ((Whole.cubePre partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).cost : ℝ) + ((n + 2 : ℕ) : ℝ) := by
      change ((Gap.pre partsT n U Q ω a).cost : ℝ) = _
      rw [e, cost_bind, f2]; push_cast; ring
    rw [c]
    exact (Gap.growth hn U C (Nat.cast_nonneg _) (by push_cast; linarith) (by push_cast; linarith) g2).trans (m3 _ (by linarith))
  · set X : ℝ := K * (((n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C with hX
    have c1 := Gap.runO_cost (B := Whole.cubeAssign partsT (Gap.par n U) (Gap.par_one n U) Q pre.val.1) (T0 := pre.val.2) (U := U) (adv := adv) i
    have c2 := (g3 _ (hnum i hi)).1
    have c3 := Gap.num_le (U := U) adv (run i).val.2 i
    rw [Gap.runL_cost] at c2
    have c4 : ((run i).cost : ℝ) ≤ Gap.num U adv (run i).val.2 i * (X + 5) := by
      have c1 : ((run i).cost : ℝ) ≤ 5 * (Gap.num U adv (run i).val.2 i : ℕ) + ((∑ j ∈ range (Gap.num U adv (run i).val.2 i), Gap.tm (Whole.cubeAssign partsT (Gap.par n U) (Gap.par_one n U) Q pre.val.1) pre.val.2 (Gap.advB U adv) j : ℕ) : ℝ) := by
        exact_mod_cast c1
      linarith
    have g := Gap.growth_one hn U C (le_of_eq hX)
    have c5 : ((Gap.num U adv (run i).val.2 i : ℕ) : ℝ) ≤ ((∑ j ∈ range i, ((adv ((run i).val.2.take j)).length + 1) : ℕ) : ℝ) := by exact_mod_cast c3
    refine c4.trans ((mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right c5 ?_))
    have := Gap.constE_ge K C; have := abs_nonneg K
    have hL : 0 ≤ Real.log (n + U) := Real.log_nonneg (by have : (0 : ℝ) ≤ U := Nat.cast_nonneg _; linarith)
    have : 0 ≤ Gap.constE K C := by linarith
    positivity

end RangeLIS.PaperText
