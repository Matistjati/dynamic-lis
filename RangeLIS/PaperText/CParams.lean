import RangeLIS.PaperText.CBlock
import RangeLIS.PaperText.CTrueHistory

/-! # §"The total cost, amortised": the parameters, and part (a) of Theorem 1.1 of paper 1 for the procedures of the text -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-- "Let `S = max(2, ⌈n^{1/3}⌉)` and `M = S²`." -/
noncomputable def cubePar (n U : ℕ) : Par := ⟨n, U, max 2 ⌈(n : ℝ) ^ (1/3 : ℝ)⌉₊⟩

theorem cubePar_S {n U : ℕ} (hn : 2 ≤ n) : 2 ≤ (cubePar n U).S ∧ (n : ℝ) ^ (1/3 : ℝ) ≤ (cubePar n U).S ∧ ((cubePar n U).S : ℝ) ≤ 2 * (n : ℝ) ^ (1/3 : ℝ) ∧
    1 ≤ (n : ℝ) ^ (1/3 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1/3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  refine ⟨le_max_left _ _, ?_, ?_, h1⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  · change ((max 2 ⌈(n : ℝ) ^ (1/3 : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le (by push_cast; linarith) (by have := Nat.ceil_lt_add_one (a := (n : ℝ) ^ (1/3 : ℝ)) (by positivity); linarith)

theorem cube_pow {n : ℕ} : ((n : ℝ) ^ (1/3 : ℝ)) ^ 3 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- "So `M = O(n^{2/3})`, and there are `n' = ⌈n/M⌉ = O(n^{1/3})` blocks", and the last sum of the proof: `S + M/S + n/M + 1 = O(n^{1/3})`. -/
theorem cubePar_sum {n U : ℕ} (hn : 2 ≤ n) : let c := cubePar n U
    ((c.M : ℝ) ≤ 4 * (n : ℝ) ^ (2/3 : ℝ)) ∧ ((c.n' : ℝ) ≤ 2 * (n : ℝ) ^ (1/3 : ℝ)) ∧
    (c.S : ℝ) + c.M / c.S + n / c.M + 1 ≤ 6 * (n : ℝ) ^ (1/3 : ℝ) := by
  intro c
  obtain ⟨h1, h2, h3, h4⟩ := cubePar_S (U := U) hn
  have h5 := cube_pow (n := n)
  set x := (n : ℝ) ^ (1/3 : ℝ)
  have h1' : 2 ≤ c.S := h1
  have hS : (0 : ℝ) < c.S := by exact_mod_cast (by omega : 0 < c.S)
  have hM : (c.M : ℝ) = (c.S : ℝ) ^ 2 := by exact_mod_cast rfl
  have hM0 : (0 : ℝ) < c.M := by rw [hM]; positivity
  have e1 : (n : ℝ) / c.M ≤ x := by
    rw [div_le_iff₀ hM0, hM, ← h5]
    have := pow_le_pow_left₀ (by linarith) h2 2
    calc x ^ 3 = x * x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
  have e2 : (n : ℝ) ^ (2/3 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hM, e2]; have := pow_le_pow_left₀ hS.le h3 2; nlinarith
  · have h6 : (c.n' : ℝ) ≤ ((c.n + c.M - 1 : ℕ) : ℝ) / c.M := Nat.cast_div_le
    have h7 : ((c.n + c.M - 1 : ℕ) : ℝ) ≤ n + c.M := by exact_mod_cast Nat.sub_le (c.n + c.M) 1
    have h8 : ((c.n + c.M - 1 : ℕ) : ℝ) / c.M ≤ n / c.M + 1 := by
      rw [div_add_one hM0.ne']; exact div_le_div_of_nonneg_right h7 hM0.le
    linarith
  · have : (c.M : ℝ) / c.S = c.S := by rw [hM]; field_simp
    rw [this]; linarith

/-- "As `t ≤ n^B`, this is at most `n^{-B}` for some `Q = O(log n)`, where the constant depends on `B` only. The random numbers have
`Q ⌈log₂(1600 M)⌉ = O(log² n)` bits." -/
theorem error_bound {B : ℝ} (hB : 1 ≤ B) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ,
    ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧ ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      ((cubePar n U).n' + 4 * t : ℝ) * (2 * (cubePar n U).M) ^ 2 * (31 / 32) ^ Q ≤ (n : ℝ) ^ (-B) := by
  set l := Real.log (32 / 31) with hl
  have l0 : 0 < l := Real.log_pos (by norm_num)
  set q := (2 * B + 11) / l + 2 with hq
  have q0 : 2 ≤ q := by have : 0 ≤ (2 * B + 11) / l := div_nonneg (by linarith) l0.le
                        linarith
  refine ⟨q * 30, fun n U hn => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have ln : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  obtain ⟨h1, h2, h3, h4⟩ := cubePar_S (U := U) hn
  obtain ⟨m1, -, -⟩ := cubePar_sum (U := U) hn
  have m2 : ((cubePar n U).M : ℝ) ≤ 4 * n := m1.trans (by
    have : (n : ℝ) ^ (2/3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at this; linarith)
  have M0 : 1 ≤ (cubePar n U).M := Nat.one_le_pow _ _ (by omega)
  set Q := ⌈(2 * B + 11) * Real.log n / l⌉₊ with hQ
  have Q1 : (2 * B + 11) * Real.log n / l ≤ Q := Nat.le_ceil _
  have Q2 : (Q : ℝ) ≤ q * Real.log n := by
    have := Nat.ceil_lt_add_one (a := (2 * B + 11) * Real.log n / l) (div_nonneg (mul_nonneg (by linarith) (by linarith)) l0.le)
    have e : (2 * B + 11) * Real.log n / l = (2 * B + 11) / l * Real.log n := by ring
    have e' : q * Real.log n = (2 * B + 11) / l * Real.log n + 2 * Real.log n := by rw [hq]; ring
    rw [← hQ] at this
    linarith
  have b1 : (bits (cubePar n U).M : ℝ) ≤ 30 * Real.log n := by
    have h5 : 1 < 1600 * (cubePar n U).M := by omega
    have h6 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h5
    have h7 : ((2 : ℝ) ^ (Nat.clog 2 (1600 * (cubePar n U).M)).pred) ≤ (n : ℝ) ^ 14 := by
      have : ((2 : ℝ) ^ (Nat.clog 2 (1600 * (cubePar n U).M)).pred) ≤ 1600 * (cubePar n U).M := by exact_mod_cast h6.le
      have h8 : (2 : ℝ) ^ 13 ≤ (n : ℝ) ^ 13 := pow_le_pow_left₀ (by norm_num) hn' 13
      have : (n : ℝ) ^ 14 = n ^ 13 * n := by ring
      nlinarith
    have h8 := Real.log_le_log (by positivity) h7
    rw [Real.log_pow, Real.log_pow] at h8
    have h9 := Real.log_two_gt_d9
    have h10 : (bits (cubePar n U).M : ℝ) ≤ ((Nat.clog 2 (1600 * (cubePar n U).M)).pred : ℕ) + 1 := by
      unfold bits; exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 (1600 * (cubePar n U).M) ≤ (Nat.clog 2 (1600 * (cubePar n U).M)).pred + 1)
    have h11 : (0 : ℝ) ≤ ((Nat.clog 2 (1600 * (cubePar n U).M)).pred : ℕ) := Nat.cast_nonneg _
    push_cast at h8; nlinarith
  refine ⟨Q, ?_, ?_, fun t ht => ?_⟩
  · push_cast
    calc (Q : ℝ) * bits (cubePar n U).M ≤ (q * Real.log n) * (30 * Real.log n) := mul_le_mul Q2 b1 (Nat.cast_nonneg _) (by nlinarith)
      _ = _ := by ring
  · nlinarith
  · have e1 : (31 / 32 : ℝ) ^ Q ≤ (n : ℝ) ^ (-(2 * B + 11)) := by
      rw [Real.rpow_def_of_pos n0, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      have : Real.log (31 / 32) = -l := by rw [hl, ← Real.log_inv]; norm_num
      rw [this]
      rw [div_le_iff₀ l0] at Q1; nlinarith
    have e2 : ((cubePar n U).n' : ℝ) ≤ (n : ℝ) ^ B := by
      have a : (cubePar n U).n' ≤ n := by
        have h5 : (cubePar n U).n' * (cubePar n U).M ≤ n + (cubePar n U).M - 1 := Nat.div_mul_le_self _ _
        by_contra h6
        have h7 : (n + 1) * (cubePar n U).M ≤ (cubePar n U).n' * (cubePar n U).M := Nat.mul_le_mul_right _ (by omega)
        have h8 : n * 1 ≤ n * (cubePar n U).M := Nat.mul_le_mul_left _ M0
        rw [add_mul] at h7; omega
      calc ((cubePar n U).n' : ℝ) ≤ n := by exact_mod_cast a
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
    have e3 : (2 * (cubePar n U).M : ℝ) ^ 2 ≤ 64 * (n : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (cubePar n U).M := Nat.cast_nonneg _
      nlinarith
    have e4 : (320 : ℝ) ≤ (n : ℝ) ^ 9 := (by norm_num : (320 : ℝ) ≤ 2 ^ 9).trans (pow_le_pow_left₀ (by norm_num) hn' 9)
    have pB : 0 < (n : ℝ) ^ B := Real.rpow_pos_of_pos n0 B
    calc ((cubePar n U).n' + 4 * t : ℝ) * (2 * (cubePar n U).M) ^ 2 * (31 / 32) ^ Q
        ≤ (5 * (n : ℝ) ^ B) * (64 * (n : ℝ) ^ 2) * (n : ℝ) ^ (-(2 * B + 11)) := by
          refine mul_le_mul (mul_le_mul (by linarith) e3 (by positivity) (by positivity)) e1 (by positivity) (by positivity)
      _ = 320 * ((n : ℝ) ^ B * (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * B + 11))) := by ring
      _ ≤ (n : ℝ) ^ 9 * ((n : ℝ) ^ B * (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * B + 11))) := mul_le_mul_of_nonneg_right e4 (by positivity)
      _ = (n : ℝ) ^ (-B) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add n0, ← Real.rpow_add n0, ← Real.rpow_add n0]; congr 1; push_cast; ring

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- `lem:true-history`, second part, for the operations of the text: no hypothesis about the operations is left. -/
theorem lem_true_history_text (c : Par) (hS : 2 ≤ c.S) {A : Arr} (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (t Q : ℕ)
    (χ : Fin Q → ℕ) (h : c.AllCov A adv t χ) : ∀ i ≤ t, (c.run (textOps c.S c.M c.Y Q) χ A adv i).2 = (c.true A adv i).2 ∧
      (c.run (textOps c.S c.M c.Y Q) χ A adv i).1.toSkel = (c.true A adv i).1 ∧
      ∀ q ∈ (c.run (textOps c.S c.M c.Y Q) χ A adv i).1.calls, q.Good c.S c.M c.Y χ :=
  (lem_true_history c hS hA hadv t Q).2 _ (thm_block hS rfl (Nat.mul_pos (by omega) (Nat.succ_pos _))).1 χ h

/-- **Part (a) of Theorem 1.1 of paper 1 for the procedures of the text** (what that covers: see `thm_cube_a`), with the text's parameters `S`, `M`, `Q` and `textOps`:
`O(log² n)` random bits, and with probability at least `1 - n^{-B}` all `t ≤ n^B` reported lengths are those of the true history, which are the lengths
`LIS(A[1..n])` (see `Par.true`). No program of the library is used. The time is not part of it. -/
theorem thm_cube_a_text {B : ℝ} (hB : 1 ≤ B) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ A, Small n U A → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ Pr fun χ : Rnd (cubePar n U).M Q => ∀ i ≤ t,
        ((cubePar n U).run (textOps (cubePar n U).S (cubePar n U).M (cubePar n U).Y Q) (fun q => (χ q : ℕ)) A adv i).2 = ((cubePar n U).true A adv i).2 := by
  obtain ⟨K, hK⟩ := error_bound hB
  refine ⟨K, fun n U hn => ?_⟩
  obtain ⟨Q, h1, -, h2⟩ := hK n U hn
  refine ⟨Q, h1, fun A hA adv hadv t ht => ?_⟩
  have hS := (cubePar_S (U := U) hn).1
  have H := lem_true_history (cubePar n U) hS hA hadv t Q
  have hY : 1 ≤ (cubePar n U).Y := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h3 := h2 t ht
  have h4 := H.1
  refine le_trans (b := 1 - ((cubePar n U).n' + 4 * t : ℝ) * (2 * (cubePar n U).M) ^ 2 * (31 / 32) ^ Q) (by linarith) (h4.trans ?_)
  exact Pr_mono fun χ h i hi => (H.2 _ (thm_block hS rfl hY).1 _ h i hi).1

end RangeLIS.PaperText
