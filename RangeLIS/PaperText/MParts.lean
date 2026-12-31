import RangeLIS.PaperText.DBackSum

set_option linter.style.longLine false

/-!
# Theorem 1.1 of paper 1 for any program for the scores, 1: the parts and the prices

`Parts` is what the whole program takes from the section on the scores: the structures (`Scores`) with their price, and their builds (`ScoreBuild`). The files `MParts.lean`, `MPartsSum.lean`,
`MPartsCube.lean` are the last part of the library's proof (from `unitCost` to `thm_cube_program`) with such a `P` in the place of `theScores` and `theBuild`. No step of the proof changes.
So other programs for static scores, legs or strips need only a new `P`. `libraryParts` gives the program of `thm_cube_program` (`MPartsCube.lean`).
-/

open Finset

namespace RangeLIS.PaperText.Cube.Whole

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps Background

/-- **The parts for the scores.** The price of a value is `k·lg(M+Y)^e`; a change of a short window costs `τS`, one of a layer `τ(S+(r+1)(1+D/S))`, and a build `τ(m_W+1)`. -/
structure Parts where
  k : ℕ
  e : ℕ
  scores : ∀ {S M Y τ : ℕ}, 1 ≤ S → k * DynLIS.CubeOuter.lg (M + Y) ^ e ≤ τ → Scores S M Y τ (τ * S) (fun D r => τ * (S + (r + 1) * (1 + D / S)))
  build : ∀ {S M Y τ : ℕ} (hS : 1 ≤ S) (hτ : k * DynLIS.CubeOuter.lg (M + Y) ^ e ≤ τ), ScoreBuild (scores hS hτ) τ

/-- The parts of the library. -/
noncomputable def libraryParts : Parts := ⟨score_price.choose.c, score_price.choose.e, theScores, theBuild⟩

variable (P : Parts)

/-- **The price `τ = Õ(1)`** of one operation of a search tree and of one value of the scores. -/
noncomputable def unitCost (c : Par) : ℕ := max (dictCost c.Y) (P.k * DynLIS.CubeOuter.lg (c.M + c.Y) ^ P.e)

/-- The price `τ` against the logarithms. -/
theorem unitCost_le (c : Par) : unitCost P c ≤ (14 + P.k) * logs c ^ (P.e + 1) := by
  obtain ⟨g1, -, -, g4⟩ := logs_ge c
  have gp : 1 ≤ logs c := by unfold logs; omega
  refine max_le (g4.trans ?_) ?_
  · exact Nat.mul_le_mul (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  · exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left g1 _).trans (Nat.pow_le_pow_right gp (Nat.le_succ _)))

/-- **All prices of the text**: with one exponent `C`, which does not depend on the number `Q` of the random numbers, and with `D` after the constant for `Q`. -/
theorem cube_prices : ∃ C : ℕ, ∀ K0 : ℝ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n U Q : ℕ, 2 ≤ n → (Q : ℝ) ≤ K0 * Real.log n →
    (unitCost P (cubePar n U) : ℝ) ≤ D * Real.log (n + U) ^ C ∧
    ((5 * (unitCost P (cubePar n U) * (cubePar n U).S) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C ∧
    ((planPrice Q (unitCost P (cubePar n U)) (cubePar n U).M (cubePar n U).Y (unitCost P (cubePar n U)) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (2/3 : ℝ) * Real.log (n + U) ^ C := by
  refine ⟨P.e + 5, fun K0 => ?_⟩
  have k0 := abs_nonneg K0
  refine ⟨160 * ((14 + (P.k : ℝ)) * 21 ^ (P.e + 1)) +
    46305 * (|K0| + 2) * (1572 * 2 ^ (P.e + 1) + 4 * ((14 + (P.k : ℝ)) * 21 ^ (P.e + 1))), by positivity, fun n U Q hn hQ => ?_⟩
  obtain ⟨hS, -, S2, x1⟩ := cubePar_S (U := U) hn
  obtain ⟨m1, -, -⟩ := cubePar_sum (U := U) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have lg1 := logs_le (U := U) hn
  have e2 : (n : ℝ) ^ (2/3 : ℝ) = ((n : ℝ) ^ (1/3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [e2] at m1 ⊢
  have t0 := unitCost_le P (cubePar n U)
  obtain ⟨-, g2, g3, -⟩ := logs_ge (cubePar n U)
  have eg : logs (cubePar n U) = lgY (cubePar n U).Y + (Nat.log 2 (cubePar n U).M + 1) + 3 := rfl
  have p := planPrice_le (Q := Q) (u := unitCost P (cubePar n U)) (τ := unitCost P (cubePar n U)) (by omega : 1 ≤ logs (cubePar n U)) g2 g3 (by omega) (by omega) le_rfl
  have gL : (logs (cubePar n U) : ℝ) ≤ 21 * Real.log (n + U) := by rw [eg]; push_cast; linarith
  have b2 : (Q : ℝ) + 1 ≤ (|K0| + 2) * Real.log (n + U) := by
    have : K0 * Real.log n ≤ |K0| * Real.log (n + U) := mul_le_mul (le_abs_self K0) lN (by linarith) k0
    linarith
  generalize unitCost P (cubePar n U) = t at *
  generalize logs (cubePar n U) = g at *
  generalize P.k = k at *
  generalize P.e = e at *
  generalize planPrice Q t (cubePar n U).M (cubePar n U).Y t = pp at *
  obtain ⟨r1, r2, r3⟩ := price_sum (e := e) (by linarith : 1 / 2 ≤ Real.log (n + U)) x1 (Nat.cast_nonneg k) (by linarith : 0 ≤ |K0| + 2) (Nat.cast_nonneg t) (Nat.cast_nonneg g)
    (by positivity : 0 ≤ (Q : ℝ) + 1) (Nat.cast_nonneg _) (Nat.cast_nonneg _) gL (by exact_mod_cast t0) S2 m1 b2
  exact ⟨r1, by push_cast; exact r2, le_trans (by exact_mod_cast p) r3⟩

/-- The price of a build that a job does. -/
noncomputable def cubeJobPrice (c : Par) (Q : ℕ) : ℕ := rowPriceW Q c.M (lgY c.Y) (unitCost P c) (planPrice Q (unitCost P c) c.M c.Y (unitCost P c))

/-- **The budget `G` of a round**: "by `thm:block` there is a number `G = Õ(1)` such that an external event takes at most `G` steps, a local event at most `G(S+⌊M/S⌋)` and a build at most `G(M+1)`."
It is made from the proved prices of the three operations. **It is a number that the program reads** (the prices in the amortised theorem were not). It is an explicit expression in `Q`, `S`, `M`,
the logarithms `lgY Y`, `⌊log₂ M⌋+1`, and `unitCost c = max (dictCost Y) (κ·lg(M+Y)^e)`, with **one** `κ` and one `e` for all `n`, `U`, `Q` (`scoreCost`); so this is one program and not one for each
`n`. The numbers `κ` and `e` come from an existence theorem and are not displayed; the library's program has the explicit budget `2^300 (Q+1)² L'^44` in this place. The program does not compute
the budget: it is a parameter like `S`, `M`, `Q` (it would take `Õ(1)` steps once, which are not counted). -/
noncomputable def cubeBudget (c : Par) (Q : ℕ) : ℕ :=
  extPrice Q c.M (lgY c.Y) (unitCost P c) + (locPrice Q c.S c.M (lgY c.Y) (unitCost P c) (5 * (unitCost P c * c.S)) / c.S + 1) + (cubeJobPrice P c Q / (c.M + 1) + 1)

theorem cube_budget_ok (c : Par) (Q : ℕ) (hS : 1 ≤ c.S) :
    IsBudget c Q (lgY c.Y) (unitCost P c) (5 * (unitCost P c * c.S)) (cubeJobPrice P c Q) (cubeBudget P c Q) := by
  have l1 := le_div_mul (locPrice Q c.S c.M (lgY c.Y) (unitCost P c) (5 * (unitCost P c * c.S))) c.S hS
  have l2 := le_div_mul (cubeJobPrice P c Q) (c.M + 1) (Nat.succ_pos _)
  unfold cubeBudget
  generalize locPrice Q c.S c.M (lgY c.Y) (unitCost P c) (5 * (unitCost P c * c.S)) / c.S + 1 = y at *
  generalize cubeJobPrice P c Q / (c.M + 1) + 1 = z at *
  exact ⟨by omega, l1.trans (Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)), l2.trans (Nat.mul_le_mul_right _ (by omega))⟩

end RangeLIS.PaperText.Cube.Whole
