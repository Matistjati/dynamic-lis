import RangeLIS.PaperText.UniformError

/-!
# `thm:cube-amortised` with the parts `P`, for `Q = q·lg n`

**`cube_amortised_at`** is `Whole.cube_amortised_program` (`MPartsCube.lean`); `steps_at`, `steps_text_at` are `thm_cube_steps`, `thm_cube_steps_text`. The library's theorem has the number `Q` of the random numbers behind `∃`. Here it is `Q = q·lg n`, for one natural number `q` that depends on `B` only (`error_lg`). The proof is that of the library, word for word but for the choice of `Q`.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.Whole

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps Background DynLIS.CubeOuter

/-- `thm_cube_steps` for `Q = q·lg n`. -/
theorem steps_at {B0 : ℝ} (hB0 : 1 ≤ B0) : ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, 2 ≤ n → let Q := q * lg n; ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U
    ∀ (τ b1 B β : ℕ) (b2 : ℕ → ℕ → ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (Bd : Builder c Q Sc Dc (lgY c.Y) β), b1 ≤ B →
    (∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B) →
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun χ : Rnd c.M Q =>
        let r : Fin Q → ℕ := fun q => (χ q : ℕ)
        let pre := initT Bd r a
        let run := textRun Bd r (4 * c.S * Q + c.S + 2) pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        pre.cost ≤ c.n' * (β + c.M * (3 * τ + 1) + 8) + 9 ∧
        ∀ t' ≤ t, RepT c r Sc Dc (lgY c.Y) (c.true A adv t').1 (run t').val.1 ∧ (run t').val.2 = (c.run (textOps c.S c.M c.Y Q) r A adv t').2 ∧
          ((run t').cost : ℝ) ≤ t' * (K * (Real.log (n + U) ^ 6 * ((τ + 1) * ((n : ℝ) ^ (1/3 : ℝ) + B)) + β / (n : ℝ) ^ (1/3 : ℝ))) := by
  obtain ⟨q, K, hK⟩ := error_lg hB0
  refine ⟨q, max K (20000000000 * (|K| + 2) ^ 2), fun n U hn => ?_⟩
  intro Q
  obtain ⟨h1, h1', h2⟩ : ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧ _ := hK n U hn
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _)), ?_⟩
  intro c τ b1 B β b2 Sc Dc Bd hb1 hb2 A hA a ha adv hadv t ht
  obtain ⟨hS, -, -, x1⟩ := cubePar_S (U := U) hn
  have hS' : 2 ≤ c.S := hS
  have H := lem_true_history c hS hA hadv t Q
  have h3 := h2 t ht
  refine le_trans (b := 1 - (c.n' + 4 * t : ℝ) * (2 * c.M) ^ 2 * (31 / 32) ^ Q) (by linarith) (H.1.trans (Pr_mono fun χ hχ => ?_))
  intro r pre run
  have T := true_right (c := c) hS hA hadv t
  have hlam : c.Y + 1 ≤ 2 ^ lgY c.Y := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  obtain ⟨p1, p2⟩ := initT_spec (χ := r) Bd (by omega) hA ha
  have R := textRun_spec (B := B) Bd hS (Nat.succ_pos _) hlam hb1 hb2 hA hadv hχ p1
  have rt : (run t).val.2 = (c.true A adv t).2 := (R t le_rfl).2.1
  refine ⟨by rw [rt]; exact ⟨T.1, T.2.2.2⟩, p2, fun t' ht' => ?_⟩
  obtain ⟨r1, r2, e, b, r3, r4, r5⟩ := R t' ht'
  refine ⟨r1, r2.trans (lem_true_history_text c hS hA hadv t Q _ hχ t' ht').1.symm, ?_⟩
  refine (steps_le hS (Nat.succ_pos _) r3 r4 r5).trans (mul_le_mul_of_nonneg_left ((price_le (U := U) hn h1').trans ?_) (Nat.cast_nonneg _))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ Real.log (n + U) := Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `thm_cube_steps_text` for `Q = q·lg n`. -/
theorem steps_text_at {B0 : ℝ} (hB0 : 1 ≤ B0) : ∃ (q : ℕ) (K0 : ℝ), ∀ D : ℝ, 0 ≤ D → ∀ C : ℕ, ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n →
    let Q := q * lg n; ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K0 * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K0 * Real.log n ∧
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
  obtain ⟨q, K, hK⟩ := steps_at hB0
  refine ⟨q, K, fun D hD C => ?_⟩
  set E := 32 * D + 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) with hE
  have k0 := abs_nonneg K
  have E0 : 0 ≤ 125577000 * (|K| + 2) * (15 * 2 ^ C + 4 * D) := by positivity
  have E1 : 0 ≤ E := by linarith
  set K1 := (E + 2 ^ (C + 5)) ^ 2 + E * 2 ^ (C + 5 + 6) with hK1
  have k1 : 0 ≤ K1 := by positivity
  refine ⟨max (|K| * K1) (26 * E * 2 ^ (C + 5 + 6) + 33 * 2 ^ (2 * (C + 5) + 6)), fun n U hn => ?_⟩
  intro Q
  obtain ⟨h1, h1', h2⟩ : ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧ _ := hK n U hn
  refine ⟨h1, h1', ?_⟩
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

variable (P : Parts)

/-- **`thm:cube-amortised` with the parts `P`** for `Q = q·lg n`. -/
theorem cube_amortised_at : ∃ C : ℕ, 1 ≤ C ∧ ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, 2 ≤ n → let Q := q * lg n; ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins c.M Q =>
        let pre := cubePre P c hS Q ω a
        let run := cubeRun P c hS Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ t' ≤ t, ((run t').cost : ℝ) ≤ t' * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
          RepT c (rndOf Q pre.val.1) (cubeScores P c hS) (cubeDict P c) (lgY c.Y) (c.true A adv t').1 (run t').val.1 := by
  obtain ⟨C, hC⟩ := cube_prices P
  refine ⟨2 * C + 16, by omega, fun B0 hB0 => ?_⟩
  obtain ⟨q, K0, h0⟩ := steps_text_at hB0
  obtain ⟨D, hD, hp⟩ := hC K0
  obtain ⟨K, hK⟩ := h0 D hD C
  refine ⟨q, |K0| + |K| + (7 * |K0| + 8) * 2 ^ (2 * C + 14), fun n U hn => ?_⟩
  intro Q
  obtain ⟨q1, q2, h⟩ : ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K0 * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K0 * Real.log n ∧ _ := hK n U hn
  have k0 := abs_nonneg K0; have k1 := abs_nonneg K
  have k2 : 0 ≤ (7 * |K0| + 8) * 2 ^ (2 * C + 14) := by positivity
  have k3 : K0 ≤ |K0| + |K| + (7 * |K0| + 8) * 2 ^ (2 * C + 14) := by have := le_abs_self K0; linarith
  refine ⟨q1.trans (mul_le_mul_of_nonneg_right k3 (sq_nonneg _)), q2.trans (mul_le_mul_of_nonneg_right k3 (Real.log_natCast_nonneg _)), ?_⟩
  intro c hS A hA a ha adv hadv t ht
  obtain ⟨r1, r2, r3⟩ := hp n U Q hn q2
  have hM : c.M = c.S ^ 2 := rfl
  have main := h (unitCost P c) (unitCost P c * c.S) (5 * (unitCost P c * c.S)) (planPrice Q (unitCost P c) c.M c.Y (unitCost P c)) (fun D r => unitCost P c * (c.S + (r + 1) * (1 + D / c.S)))
    (le_max_left _ _) (cubeScores P c hS) (planner (P.build hS (le_max_right _ _)) (cubeDict P c) Q hS) (Nat.le_mul_of_pos_left _ (by norm_num))
    (fun D r hD h1 h2 => by
      have := Nat.mul_le_mul_left (unitCost P c) (plan_layer_price hS h1 (by rw [← hM]; exact h2) (by rw [← hM]; exact (hD.pos hS).2.2))
      exact this.trans (le_of_eq (by ring)))
    r1 r2 r3 A hA a ha adv hadv t ht
  rw [← Pr_equiv (coinsEquiv c.M Q)] at main
  refine main.trans (Pr_mono fun ω hω => ?_)
  have e : (fun q : Fin Q => ((coinsEquiv c.M Q ω q : Fin (2 ^ bits c.M)) : ℕ)) = rndOf Q (drawS ω (bits c.M)).val := funext fun q => ((drawS_spec ω).1 q).symm
  dsimp only at hω
  rw [e] at hω
  obtain ⟨w1, w2, w3⟩ := hω
  intro pre run
  refine ⟨w1, ?_, fun t' ht' => ⟨?_, (w3 t' ht').1⟩⟩
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have l2 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
    have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
    have d : (pre.cost : ℝ) = ((drawS ω (bits c.M)).cost : ℝ) + ((initT (cubeBuilder P c hS Q) (rndOf Q (drawS ω (bits c.M)).val) a).cost : ℕ) := by
      rw [← Nat.cast_add]; simp only [pre, cubePre, cost_bind, cost_pure, add_zero]
    have d1 : ((drawS ω (bits c.M)).cost : ℝ) ≤ ((Q * bits c.M : ℕ) : ℝ) + 3 * Q + 2 := by
      have := (drawS_spec ω).2; have e' : Q * (bits c.M + 3) + 2 = Q * bits c.M + 3 * Q + 2 := by ring
      rw [e'] at this; exact_mod_cast this
    rw [d]
    exact draw_sum hn' l2 lN q1 q2 d1 w2
  · refine (w3 t' ht').2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by have := le_abs_self K; linarith) (by positivity)) (pow_nonneg ?_ _)
    exact Real.log_nonneg (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                              have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
                              linarith)

end RangeLIS.PaperText.Cube.Whole
