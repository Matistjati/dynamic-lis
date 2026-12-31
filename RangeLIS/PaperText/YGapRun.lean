import RangeLIS.PaperText.YGapLis

/-!
# The runs of the new programs are runs of the old ones; the constants

`runW_eq`, `run_eq`: for the same states, with the adversary `advF`, the reports are those of the old program minus 1, and each assignment takes one step more.
`growth`: the bounds for `n+1` and `U+1` are bounds for `n` and `U` with a larger constant.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.Gap

open RangeLIS.PaperText Steps

/-- Two loops, if one assignment of the second is one assignment of the first with other arguments, the report minus 1, and one step more. -/
theorem loop {σ : Type} (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (B' : ℕ × Option ℤ → σ → Steps (σ × ℕ))
    (hB : ∀ a T, (B' a T).val = ((B (move U a) T).val.1, (B (move U a) T).val.2 - 1) ∧ (B' a T).cost = (B (move U a) T).cost + 1)
    (T0 : σ) (adv : List ℕ → ℕ × Option ℤ) (R R' : ℕ → Steps (σ × List ℕ)) (h0 : R 0 = pure (T0, [])) (h0' : R' 0 = pure (T0, []))
    (hs : ∀ i, R (i+1) = (do let r ← R i; let s ← B (advF U adv r.2) r.1; return (s.1, r.2 ++ [s.2])))
    (hs' : ∀ i, R' (i+1) = (do let r ← R' i; let s ← B' (adv r.2) r.1; return (s.1, r.2 ++ [s.2]))) :
    ∀ i, (R' i).val = ((R i).val.1, (R i).val.2.map (· - 1)) ∧ (R' i).cost = (R i).cost + i
  | 0 => by rw [h0, h0']; exact ⟨rfl, rfl⟩
  | i+1 => by
    obtain ⟨h1, h2⟩ := loop U B B' hB T0 adv R R' h0 h0' hs hs' i
    rw [hs, hs']
    simp only [val_bind, val_pure, cost_bind, cost_pure, h1, h2, (hB _ _).1, (hB _ _).2, List.map_append, List.map_cons, List.map_nil, advF]
    exact ⟨trivial, by omega⟩

variable (P : Whole.Parts) (n U Q : ℕ)

theorem assignW_eq (x : Array ℕ) (a : ℕ × Option ℤ) (T : WSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U))) :
    (assignW P n U Q x a T).val = ((Whole.cubeAssignW P (par n U) (par_one n U) Q x (move U a) T).val.1, (Whole.cubeAssignW P (par n U) (par_one n U) Q x (move U a) T).val.2 - 1) ∧
    (assignW P n U Q x a T).cost = (Whole.cubeAssignW P (par n U) (par_one n U) Q x (move U a) T).cost + 1 := by
  simp only [assignW, val_bind, cost_bind, val_pure, cost_pure, cost_tick]
  exact ⟨trivial, by omega⟩

theorem assign_eq (x : Array ℕ) (a : ℕ × Option ℤ) (T : TSt (par n U) Q (Whole.cubeScores P (par n U) (par_one n U)) (Whole.cubeDict P (par n U))) :
    (assign P n U Q x a T).val = ((Whole.cubeAssign P (par n U) (par_one n U) Q x (move U a) T).val.1, (Whole.cubeAssign P (par n U) (par_one n U) Q x (move U a) T).val.2 - 1) ∧
    (assign P n U Q x a T).cost = (Whole.cubeAssign P (par n U) (par_one n U) Q x (move U a) T).cost + 1 := by
  simp only [assign, val_bind, cost_bind, val_pure, cost_pure, cost_tick]
  exact ⟨trivial, by omega⟩

theorem runW_eq (T : Whole.CubeStateW P (par n U) (par_one n U) Q) (adv : List ℕ → ℕ × Option ℤ) (i : ℕ) :
    (runW P n U Q T adv i).val = ((Whole.cubeRunW P (par n U) (par_one n U) Q T (advF U adv) i).val.1, (Whole.cubeRunW P (par n U) (par_one n U) Q T (advF U adv) i).val.2.map (· - 1)) :=
  (loop U (Whole.cubeAssignW P (par n U) (par_one n U) Q T.1) (assignW P n U Q T.1) (assignW_eq P n U Q T.1) T.2 adv
    (Whole.cubeRunW P (par n U) (par_one n U) Q T (advF U adv)) (runW P n U Q T adv) rfl (by rw [runW]) (Whole.cubeRunW_succ P (par n U) (par_one n U) Q T (advF U adv)) (fun i => by rw [runW]) i).1

theorem run_eq (T : Whole.CubeState P (par n U) (par_one n U) Q) (adv : List ℕ → ℕ × Option ℤ) (i : ℕ) :
    (run P n U Q T adv i).val = ((Whole.cubeRun P (par n U) (par_one n U) Q T (advF U adv) i).val.1, (Whole.cubeRun P (par n U) (par_one n U) Q T (advF U adv) i).val.2.map (· - 1)) ∧
    (run P n U Q T adv i).cost = (Whole.cubeRun P (par n U) (par_one n U) Q T (advF U adv) i).cost + i :=
  loop U (Whole.cubeAssign P (par n U) (par_one n U) Q T.1) (assign P n U Q T.1) (assign_eq P n U Q T.1) T.2 adv
    (Whole.cubeRun P (par n U) (par_one n U) Q T (advF U adv)) (run P n U Q T adv) (Whole.cubeRun_zero P (par n U) (par_one n U) Q T (advF U adv)) (by rw [run])
    (Whole.cubeRun_succ P (par n U) (par_one n U) Q T (advF U adv)) (fun i => by rw [run]) i

/-! ## The constants -/

/-- The constant for `n`, `U`, if `K` is the one for `n+1`, `U+1`. -/
noncomputable def constE (K : ℝ) (C : ℕ) : ℝ := 2 * (Real.log 2 ^ C)⁻¹ + |K| * 2 ^ (C + 2)

variable {n U}

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `log(n+1) ≤ 2 log n`, and the same for `n+U`. -/
theorem logs (hn : 2 ≤ n) (U : ℕ) : Real.log 2 ≤ Real.log n ∧ Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log n ∧ Real.log 2 ≤ Real.log (n + U) ∧
    Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (n + U) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  refine ⟨Real.log_le_log (by norm_num) h2, ?_, Real.log_le_log (by norm_num) (by linarith), ?_⟩
  · rw [show 2 * Real.log n = Real.log ((n : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by push_cast; nlinarith)
  · rw [show 2 * Real.log (n + U) = Real.log (((n : ℝ) + U) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by push_cast; nlinarith)

theorem constE_ge (K : ℝ) (C : ℕ) : 4 * |K| ≤ constE K C := by
  have h1 : (0 : ℝ) ≤ 2 * (Real.log 2 ^ C)⁻¹ := by have := log_two_pos; positivity
  have h2 : (4 : ℝ) ≤ 2 ^ (C + 2) := by
    rw [pow_add]; have : (1 : ℝ) ≤ 2 ^ C := one_le_pow₀ (by norm_num); linarith
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
  unfold constE; linarith

/-- The random bits. -/
theorem growth_bits (hn : 2 ≤ n) {K x y : ℝ} (C : ℕ) (hx : x ≤ K * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) (hy : y ≤ K * Real.log ((n + 1 : ℕ) : ℝ)) :
    x ≤ constE K C * Real.log n ^ 2 ∧ y ≤ constE K C * Real.log n := by
  obtain ⟨h1, h2, -, -⟩ := logs hn 0
  have h0 := log_two_pos
  have h3 : (0 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hK := constE_ge K C
  have ha := le_abs_self K
  have hp := abs_nonneg K
  constructor
  · calc x ≤ |K| * (2 * Real.log n) ^ 2 := hx.trans (mul_le_mul ha (pow_le_pow_left₀ h3 h2 2) (by positivity) hp)
      _ = 4 * |K| * Real.log n ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  · calc y ≤ |K| * (2 * Real.log n) := hy.trans (mul_le_mul ha h2 h3 hp)
      _ ≤ 4 * |K| * Real.log n := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

/-- **The time**: `z` more steps, for a factor `m ≥ 1` that becomes at most twice as large (`n` or `n^(1/3)`). -/
theorem growth (hn : 2 ≤ n) (U C : ℕ) {K m m' z x : ℝ} (hm : 0 ≤ m') (hm' : m' ≤ 2 * m) (hz : z ≤ 2 * m)
    (hx : x ≤ K * m' * Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C) : x + z ≤ constE K C * m * Real.log (n + U) ^ C := by
  obtain ⟨-, -, h1, h2⟩ := logs hn U
  have h0 := log_two_pos
  set L := Real.log (n + U)
  have hL : 0 < L := h0.trans_le h1
  have h3 : (0 : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; have : (0 : ℝ) ≤ U := Nat.cast_nonneg _; linarith)
  have hmm : 0 ≤ m := by linarith
  have e1 : x ≤ |K| * 2 ^ (C + 2) * m * L ^ C := by
    calc x ≤ |K| * (2 * m) * (2 * L) ^ C := hx.trans (mul_le_mul (mul_le_mul (le_abs_self K) hm' hm (abs_nonneg K)) (pow_le_pow_left₀ h3 h2 C) (by positivity) (by positivity))
      _ = |K| * 2 ^ (C + 1) * m * L ^ C := by rw [mul_pow]; ring
      _ ≤ _ := by
        have : (2 : ℝ) ^ (C + 1) ≤ 2 ^ (C + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have := abs_nonneg K
        gcongr
  have e2 : 1 ≤ (Real.log 2 ^ C)⁻¹ * L ^ C := by
    rw [inv_mul_eq_div, one_le_div (by positivity)]; exact pow_le_pow_left₀ h0.le h1 C
  have e3 : z ≤ 2 * (Real.log 2 ^ C)⁻¹ * m * L ^ C := by
    calc z ≤ 2 * m * 1 := by linarith
      _ ≤ 2 * m * ((Real.log 2 ^ C)⁻¹ * L ^ C) := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = _ := by ring
  unfold constE; linarith [show (2 * (Real.log 2 ^ C)⁻¹ + |K| * 2 ^ (C + 2)) * m * L ^ C = 2 * (Real.log 2 ^ C)⁻¹ * m * L ^ C + |K| * 2 ^ (C + 2) * m * L ^ C by ring]

theorem cbrt (hn : 2 ≤ n) : (1 : ℝ) ≤ (n : ℝ) ^ (1/3 : ℝ) ∧ (((n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) ≤ 2 * (n : ℝ) ^ (1/3 : ℝ) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow (by linarith) (by norm_num), ?_⟩
  calc (((n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) ≤ (8 * (n : ℝ)) ^ (1/3 : ℝ) := Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by norm_num)
    _ = 2 * (n : ℝ) ^ (1/3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- The number of assignments and the probability. -/
theorem horizon (hn : 2 ≤ n) {B0 : ℝ} (hB : 1 ≤ B0) {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ B0) : (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ B0 ∧ 1 - (n : ℝ) ^ (-B0) ≤ 1 - ((n + 1 : ℕ) : ℝ) ^ (-B0) := by
  have h2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨ht.trans (Real.rpow_le_rpow h2.le h3 (by linarith)), sub_le_sub_left (Real.rpow_le_rpow_of_nonpos h2 h3 (by linarith)) 1⟩

end RangeLIS.PaperText.Cube.Gap
