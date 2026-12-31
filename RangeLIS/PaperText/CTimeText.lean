import RangeLIS.PaperText.CTimePlan
import RangeLIS.PaperText.CTimeDict

/-! # Time, 38: `thm:cube-amortised` for the algorithm of the text, with steps and with the prices of the text -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps

theorem Cube.cubePar_one (n U : ℕ) : 1 ≤ (cubePar n U).S := le_trans (by norm_num) (le_max_left 2 _)
theorem Cube.lgY_ok (Y : ℕ) : Y + 1 ≤ 2 ^ lgY Y := (Nat.lt_pow_succ_log_self (by norm_num) _).le

theorem Cube.last_le {K K1 K2 V x P : ℝ} (hV : 0 ≤ V) (h : V ≤ K1 * x * P) (x0 : 0 ≤ x) (P0 : 0 ≤ P) : K * V ≤ max (|K| * K1) K2 * x * P :=
  calc K * V ≤ |K| * V := mul_le_mul_of_nonneg_right (le_abs_self K) hV
    _ ≤ |K| * (K1 * x * P) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |K| * K1 * x * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) x0) P0

/-- The price of a build with the prices of the text. -/
theorem Cube.build_sum {L x D K τ β M q m l : ℝ} {C : ℕ} (hL : 1 / 2 ≤ L) (hD : 0 ≤ D) (hK : 0 ≤ K) (τ0 : 0 ≤ τ) (M0 : 0 ≤ M) (m0 : 0 ≤ m) (l0 : 0 ≤ l)
    (h1 : τ ≤ D * L ^ C) (h3 : β ≤ D * x ^ 2 * L ^ C) (h5 : M ≤ 4 * x ^ 2) (hq : q ≤ K * L) (hm : l + m ≤ 15 * L) :
    β + 9302 * (q * m * (M * (l ^ 2 * (l + 2 * τ)))) ≤ (32 * D + 125577000 * K * (15 * 2 ^ C + 4 * D)) * x ^ 2 * L ^ (C + 5) := by
  have L0 : 0 < L := by linarith
  have one : ∀ k : ℕ, 1 ≤ 2 ^ k * L ^ k := fun k => by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have a1 : l + 2 * τ ≤ (15 * 2 ^ C + 4 * D) * L ^ (C + 1) := by
    have b1 := mul_le_mul_of_nonneg_left (one C) (by positivity : 0 ≤ 15 * L)
    have b2 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * L by linarith) (by positivity : 0 ≤ 2 * D * L ^ C)
    have e : (15 * 2 ^ C + 4 * D) * L ^ (C + 1) = 15 * L * (2 ^ C * L ^ C) + 2 * D * L ^ C * (2 * L) := by ring
    rw [e]; linarith
  have a2 : l ^ 2 ≤ (15 * L) ^ 2 := pow_le_pow_left₀ l0 (by linarith) 2
  have a3 : q * m * (M * (l ^ 2 * (l + 2 * τ))) ≤ (K * L) * (15 * L) * ((4 * x ^ 2) * ((15 * L) ^ 2 * ((15 * 2 ^ C + 4 * D) * L ^ (C + 1)))) :=
    mul_le_mul (mul_le_mul hq (by linarith) m0 (by positivity)) (mul_le_mul h5 (mul_le_mul a2 a1 (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
  have a4 : D * x ^ 2 * L ^ C * 1 ≤ D * x ^ 2 * L ^ C * (2 ^ 5 * L ^ 5) := mul_le_mul_of_nonneg_left (one 5) (by positivity)
  have e : (32 * D + 125577000 * K * (15 * 2 ^ C + 4 * D)) * x ^ 2 * L ^ (C + 5) =
    D * x ^ 2 * L ^ C * (2 ^ 5 * L ^ 5) + 9302 * ((K * L) * (15 * L) * ((4 * x ^ 2) * ((15 * L) ^ 2 * ((15 * 2 ^ C + 4 * D) * L ^ (C + 1))))) := by ring
  rw [e]; linarith

/-- **`thm:cube-amortised` for the algorithm of the text, with the prices of the text.** There is a constant `K₀` for the number `Q` of random numbers, and then for every `D`, `C` a constant `K` with: if a value of the scores takes `τ ≤ D log^C(n+U)` steps (`τ` is also the price of an
operation of a search tree, `dictCost`, which is `O(log(n+U))`), a change of the scores by one point `B ≤ D n^{1/3} log^C(n+U)` steps ("`Õ(S+M/S)`", (F1) and (F2)), and the plan of a copy (windows, ranks, layers, first structures for the
scores) `β ≤ D n^{2/3} log^C(n+U)` steps ("`Õ(M)`"), then with `O(log² n)` random bits and probability at least `1-n^{-B₀}`: all `t` reports are right; preprocessing takes `O(n log^{C'}(n+U))` steps;
and "for every `t' ≤ t` the first `t'` assignments, with their reports, take at most `t'·O(n^{1/3} log^{C'}(n+U))` time together"; and after them all stored
objects equal their definitions (`RepT`). Here `C' = 2C+16`. The program is `initT` and `textRun`, with
`Build` as in `Planner.builder`: the plan, then all trees. See `thm_cube_steps` for what is proved, what is a hypothesis (here only `Scores` and `Planner`; both are
fulfilled by programs with these prices, `theScores` and `planner`, and `thm_cube_amortised_program` in `CPlanThm.lean` puts them in) and what is not counted. -/
theorem thm_cube_steps_text {B0 : ℝ} (hB0 : 1 ≤ B0) : ∃ K0 : ℝ, ∀ D : ℝ, 0 ≤ D → ∀ C : ℕ, ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n →
    ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K0 * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K0 * Real.log n ∧
    let c := cubePar n U
    ∀ (τ b1 B β : ℕ) (b2 : ℕ → ℕ → ℕ) (hτ : dictCost c.Y ≤ τ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Pl : Planner c Q Sc (treeDict c.Y hτ) β), b1 ≤ B →
    (∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B) →
    (τ : ℝ) ≤ D * Real.log (n + U) ^ C → (B : ℝ) ≤ D * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C → (β : ℝ) ≤ D * (n : ℝ) ^ (2/3 : ℝ) * Real.log (n + U) ^ C →
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun χ : Rnd c.M Q =>
        let r : Fin Q → ℕ := fun q => (χ q : ℕ)
        let Bd := Pl.builder (cubePar_one n U) (Nat.succ_pos _) (lgY_ok _)
        let pre := initT Bd r a
        let run := textRun Bd r (4 * c.S * Q + c.S + 2) pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ (2 * C + 16) ∧
        ∀ t' ≤ t, RepT c r Sc (treeDict c.Y hτ) (lgY c.Y) (c.true A adv t').1 (run t').val.1 ∧ ((run t').cost : ℝ) ≤ t' * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (2 * C + 16)) := by
  obtain ⟨K, hK⟩ := thm_cube_steps hB0
  refine ⟨K, fun D hD C => ?_⟩
  set E := 32 * D + 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) with hE
  have k0 := abs_nonneg K
  have E0 : 0 ≤ 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) := by positivity
  have E1 : 0 ≤ E := by linarith
  set K1 := (E + 2 ^ (C + 5)) ^ 2 + E * 2 ^ (C + 5 + 6) with hK1
  have k1 : 0 ≤ K1 := by positivity
  refine ⟨max (|K| * K1) (26 * E * 2 ^ (C + 5 + 6) + 33 * 2 ^ (2 * (C + 5) + 6)), fun n U hn => ?_⟩
  obtain ⟨Q, h1, h1', h2⟩ := hK n U hn
  refine ⟨Q, h1, h1', ?_⟩
  intro c τ b1 B β b2 hτ Sc Pl hb1 hb2 pτ pB pβ A hA a ha adv hadv t ht
  refine (h2 τ b1 B _ b2 Sc (treeDict c.Y hτ) (Pl.builder (cubePar_one n U) (Nat.succ_pos _) (lgY_ok _)) hb1 hb2 A hA a ha adv hadv t ht).trans (Pr_mono fun χ hχ => ?_)
  intro r Bd pre run
  obtain ⟨-, -, -, x1⟩ := cubePar_S (U := U) hn
  obtain ⟨m1, m2, -⟩ := cubePar_sum (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have L0 : 1 / 2 ≤ Real.log (n + U) := by linarith
  have L1 : 0 ≤ Real.log (n + U) := by linarith
  have e2 : (n : ℝ) ^ (2/3 : ℝ) = ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [e2] at pβ m1
  have hq : (Q : ℝ) + 1 ≤ (|K| + 2) * Real.log (n + U) := by
    have : K * Real.log n ≤ |K| * Real.log (n + U) := mul_le_mul (le_abs_self K) lN (by linarith) k0
    linarith
  have x0 : (0 : ℝ) ≤ (n : ℝ) ^ (1/3 : ℝ) := by linarith
  have one : 1 ≤ 2 ^ 5 * Real.log (n + U) ^ 5 := by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have up : ∀ y : ℝ, 0 ≤ y → D * y * Real.log (n + U) ^ C ≤ E * y * Real.log (n + U) ^ (C + 5) := fun y hy => by
    have b1 := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ D * y * Real.log (n + U) ^ C)
    have b2 : 0 ≤ 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) * (y * Real.log (n + U) ^ (C + 5)) := mul_nonneg E0 (by positivity)
    have e : E * y * Real.log (n + U) ^ (C + 5) = D * y * Real.log (n + U) ^ C * (2 ^ 5 * Real.log (n + U) ^ 5) +
      125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) * (y * Real.log (n + U) ^ (C + 5)) := by rw [hE]; ring
    rw [e]; linarith
  have pβ' : ((buildPrice Q c.M (lgY c.Y) τ β : ℕ) : ℝ) ≤ E * ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 * Real.log (n + U) ^ (C + 5) := by
    have := build_sum (β := β) (x := (n : ℝ) ^ (1/3 : ℝ)) (m := (Nat.log 2 c.M : ℕ) + 1) (l := (lgY c.Y : ℕ)) (M := c.M) L0 hD (by linarith : 0 ≤ |K| + 2) (Nat.cast_nonneg τ) (Nat.cast_nonneg _) (by positivity)
      (Nat.cast_nonneg _) pτ pβ m1 hq (logs_le (U := U) hn)
    unfold buildPrice; push_cast; exact this
  have pτ' : (τ : ℝ) ≤ E * Real.log (n + U) ^ (C + 5) := by have := up 1 (by norm_num); rw [mul_one, mul_one] at this; exact pτ.trans this
  obtain ⟨s1, s2⟩ := log_sum L0 x1 E1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg (cubePar n U).M) pτ' (pB.trans (up _ x0)) pβ' m2 m1
  rw [cube_pow] at s2
  have ex : 2 * C + 16 = 2 * (C + 5) + 6 := by ring
  rw [ex]
  refine ⟨hχ.1, ?_, fun t' ht' => ?_⟩
  · have := hχ.2.1
    have q : (pre.cost : ℝ) ≤ c.n' * ((buildPrice Q c.M (lgY c.Y) τ β : ℕ) + c.M * (3 * τ + 1) + 8) + 9 := by exact_mod_cast this
    refine q.trans (s2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (by positivity)
  · refine ⟨(hχ.2.2 t' ht').1, ?_⟩
    refine (hχ.2.2 t' ht').2.2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact last_le (by positivity) s1 x0 (by positivity)

end RangeLIS.PaperText
