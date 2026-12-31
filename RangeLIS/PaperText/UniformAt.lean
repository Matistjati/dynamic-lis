import RangeLIS.PaperText.UniformError

/-!
# Theorem 1.1 of paper 1 with the parts `P`, for `Q = q·lg n`

**`cube_at`** is `Whole.cube_program` (`MPartsCube.lean`). The library's theorem has the number `Q` of the random numbers behind `∃`. Here it is `Q = q·lg n`, for one natural number `q` that depends on `B` only (`error_lg`). The proof is that of the library, word for word but for the choice of `Q`.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.Whole

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps Background DynLIS.CubeOuter

variable (P : Parts)

/-- **Theorem 1.1 of paper 1 with the parts `P`** for `Q = q·lg n`: every single assignment. -/
theorem cube_at : ∃ C : ℕ, 1 ≤ C ∧ ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, 2 ≤ n → let Q := q * lg n; ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins c.M Q =>
        let pre := cubePreW P c hS Q ω a
        let run := cubeRunW P c hS Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, ((cubeAssignW P c hS Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ i ≤ t, RepT c (rndOf Q pre.val.1) (cubeScores P c hS) (cubeDict P c) (lgY c.Y) (c.trueW A adv i).1.toSkel (run i).val.1.main := by
  obtain ⟨C, hC⟩ := cube_prices P
  refine ⟨2 * C + 16, by omega, fun B0 hB0 => ?_⟩
  obtain ⟨q, K0, h0⟩ := error_lg (show (1 : ℝ) ≤ B0 + 1 by linarith)
  obtain ⟨D, hD, hp⟩ := hC K0
  refine ⟨q, cubeC K0 D C, fun n U hn => ?_⟩
  intro Q
  obtain ⟨q1, q2, h⟩ : ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K0 * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K0 * Real.log n ∧ _ := h0 n U hn
  have kC := cubeC_ge K0 hD C
  refine ⟨q1.trans (mul_le_mul_of_nonneg_right kC (sq_nonneg _)), q2.trans (mul_le_mul_of_nonneg_right kC (Real.log_natCast_nonneg _)), ?_⟩
  intro c hS A hA a ha adv hadv t ht
  obtain ⟨r1, -, r3⟩ := hp n U Q hn q2
  have hS2 : 2 ≤ c.S := (cubePar_S (U := U) hn).1
  have H := lem_true_history_background (c := c) hS2 hA hadv t Q
  refine le_trans (error_twice hn (h t (ht.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))))) (H.trans ?_)
  rw [← Pr_equiv (coinsEquiv c.M Q)]
  refine Pr_mono fun ω hω => ?_
  have e : (fun q : Fin Q => ((coinsEquiv c.M Q ω q : Fin (2 ^ bits c.M)) : ℕ)) = rndOf Q (drawS ω (bits c.M)).val := funext fun q => ((drawS_spec ω).1 q).symm
  rw [e] at hω
  have hg := cube_budget_ok P c Q hS
  have hB : ∀ D' r, IsScale c.S c.M D' → 2 * c.S ≤ D' → r * D' ≤ c.M → unitCost P c * (c.S + (r + 1) * (1 + D' / c.S)) ≤ 5 * (unitCost P c * c.S) := fun D' r hD' h1 h2 => by
    have := Nat.mul_le_mul_left (unitCost P c) (plan_layer_price hS h1 h2 (hD'.pos hS).2.2)
    exact this.trans (le_of_eq (by ring))
  obtain ⟨p1, p2⟩ := initW_spec (χ := rndOf Q (drawS ω (bits c.M)).val) (cubeBuilder P c hS Q) (cubeRowBuilder P c hS Q) hg hS hA ha
  obtain ⟨w1, w2⟩ := runW_spec (B := 5 * (unitCost P c * c.S)) hS2 (Nat.succ_pos _) (lgY_ok _) (Nat.le_mul_of_pos_left _ (by norm_num)) hB hg (cubeRowBuilder P c hS Q) hA hadv hω p1
  have T := true_right (c := c) hS2 hA hadv t
  obtain ⟨-, -, -, -, t2⟩ := trueW_inv hS2 hA hadv t
  intro pre run
  have rt : (run t).val.2 = (c.true A adv t).2 := (w1 t le_rfl).2.trans t2
  refine ⟨by rw [rt]; exact ⟨T.1, T.2.2.2⟩, ?_, fun i hi => ?_, fun i hi => (w1 i hi).1.main⟩
  · have d : (pre.cost : ℝ) = ((drawS ω (bits c.M)).cost : ℝ) + ((initW (cubeBuilder P c hS Q) (cubeRowBuilder P c hS Q) (rndOf Q (drawS ω (bits c.M)).val) a).cost : ℕ) := by
      rw [← Nat.cast_add]; simp only [pre, cubePreW, cost_bind, cost_pure, add_zero]
    rw [d]
    exact pre_sum P hn hD q1 q2 r1 r3 (drawS_spec ω).2 p2
  · exact assign_sum P hn hD q2 r1 r3 (w2 i hi)

end RangeLIS.PaperText.Cube.Whole
