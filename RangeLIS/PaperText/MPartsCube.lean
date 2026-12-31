import RangeLIS.PaperText.MPartsSum
import RangeLIS.PaperText.DBackCube

set_option linter.style.longLine false

/-!
# Theorem 1.1 of paper 1 for any program for the scores, 3: the whole programs

`cube_program P` is the statement of `thm_cube_program` for the parts `P`, and `cube_amortised_program P` that of `thm_cube_amortised_program`. `library_same`: with the parts of the library
the programs are those of the library. What is trusted, what is not counted, and the differences to the text are listed at these two theorems.
-/

open Finset

namespace RangeLIS.PaperText.Cube.Whole

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps Background

variable (P : Parts) (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- The structures of §"The scores", for the price `unitCost c`: the programs `read1`, `event1`, `readA`, `readB`, `event2` (`DScoresShort.lean`, `DScoresLegs.lean`). -/
noncomputable def cubeScores : Scores c.S c.M c.Y (unitCost P c) (unitCost P c * c.S) (fun D r => unitCost P c * (c.S + (r + 1) * (1 + D / c.S))) := P.scores hS (le_max_right _ _)

/-- The search trees of the library. -/
noncomputable def cubeDict : Dict c.Y (unitCost P c) := treeDict c.Y (le_max_left _ _)

/-- **`Build`**: `planP` (the points from the array, `T₀`, the cuts, the windows, the ranks, the layers, the first scores by `build1` and `build2`, the keys), then all trees by `mkCopy`. -/
noncomputable def cubeBuilder : Builder c Q (cubeScores P c hS) (cubeDict P c) (lgY c.Y) (buildPrice Q c.M (lgY c.Y) (unitCost P c) (planPrice Q (unitCost P c) c.M c.Y (unitCost P c))) :=
  (planner (P.build hS (le_max_right _ _)) (cubeDict P c) Q hS).builder hS (Nat.succ_pos _) (lgY_ok _)

/-- The state of the program: the random numbers, and then the array, the search trees of the tails at all boundaries, and the stored copies of all blocks with their keys and ages. -/
abbrev CubeState : Type := Array ℕ × TSt c Q (cubeScores P c hS) (cubeDict P c)

/-- **Preprocessing**: draw the random numbers from the bits `ω`, then build all blocks and all sets of tails. -/
noncomputable def cubePre (ω : Coins c.M Q) (a : Array (Option ℤ)) : Steps (CubeState P c hS Q) := do
  let x ← drawS ω (bits c.M)
  let T ← initT (cubeBuilder P c hS Q) (rndOf Q x) a
  return (x, T)

/-- **The run**: `t` assignments of the adversary, each with its two events, its builds and its report. The first component is the state, the second the list of the reports. It reads the
random numbers that preprocessing has stored. -/
noncomputable def cubeRun (T : CubeState P c hS Q) (adv : List ℕ → ℕ × ℤ) (t : ℕ) : Steps (TSt c Q (cubeScores P c hS) (cubeDict P c) × List ℕ) :=
  textRun (cubeBuilder P c hS Q) (rndOf Q T.1) (4 * c.S * Q + c.S + 2) T.2 adv t

/-- **The build for a job**: the points from the tree of the cells, the plan, all trees. -/
noncomputable def cubeRowBuilder : RowBuilder c Q (cubeScores P c hS) (cubeDict P c) (lgY c.Y) (cubeJobPrice P c Q) :=
  rowBuilder (P.build hS (le_max_right _ _)) (cubeDict P c) Q hS (Nat.succ_pos _) (lgY_ok _)

/-- The state: the random numbers, and then the array, the trees of the tails, and for each block the present copy, the tree of its cells and its job. -/
abbrev CubeStateW : Type := Array ℕ × WSt c Q (cubeScores P c hS) (cubeDict P c)

/-- **Preprocessing**: draw the random numbers from the bits `ω`; build the first copies and the tails (as `cubePre`); make the trees of the cells and order the second copies. -/
noncomputable def cubePreW (ω : Coins c.M Q) (a : Array (Option ℤ)) : Steps (CubeStateW P c hS Q) := do
  let x ← drawS ω (bits c.M)
  let T ← initW (cubeBuilder P c hS Q) (cubeRowBuilder P c hS Q) (rndOf Q x) a
  return (x, T)

/-- **One assignment** `A[h] := y`, `a = (h, y)`, with its report: at most two events, each with its work on the present copies and the rounds of the jobs. -/
noncomputable def cubeAssignW (x : Array ℕ) (a : ℕ × ℤ) (T : WSt c Q (cubeScores P c hS) (cubeDict P c)) : Steps (WSt c Q (cubeScores P c hS) (cubeDict P c) × ℕ) :=
  assignW (cubeRowBuilder P c hS Q) (rndOf Q x) (4 * c.S * Q + c.S + 2) (cubeBudget P c Q) a T

/-- **The run**: `i` assignments of the adversary, each by `cubeAssignW` (`cubeRunW_succ`). The state, and the list of the reports. -/
noncomputable def cubeRunW (T : CubeStateW P c hS Q) (adv : List ℕ → ℕ × ℤ) (i : ℕ) : Steps (WSt c Q (cubeScores P c hS) (cubeDict P c) × List ℕ) :=
  runW (cubeRowBuilder P c hS Q) (rndOf Q T.1) (4 * c.S * Q + c.S + 2) (cubeBudget P c Q) T.2 adv i

theorem cubeRunW_succ (T : CubeStateW P c hS Q) (adv : List ℕ → ℕ × ℤ) (i : ℕ) : cubeRunW P c hS Q T adv (i+1) = (do
    let r ← cubeRunW P c hS Q T adv i
    let s ← cubeAssignW P c hS Q T.1 (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])) := rfl

/-- **Theorem 1.1 of paper 1 with the parts `P`**: every single assignment. The statement is that of `thm_cube_program`. -/
theorem cube_program : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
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
  refine ⟨2 * C + 16, fun B0 hB0 => ?_⟩
  obtain ⟨K0, h0⟩ := error_bound (show (1 : ℝ) ≤ B0 + 1 by linarith)
  obtain ⟨D, hD, hp⟩ := hC K0
  refine ⟨cubeC K0 D C, fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := h0 n U hn
  have kC := cubeC_ge K0 hD C
  refine ⟨Q, q1.trans (mul_le_mul_of_nonneg_right kC (sq_nonneg _)), q2.trans (mul_le_mul_of_nonneg_right kC (Real.log_natCast_nonneg _)), ?_⟩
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

/-- **`thm:cube-amortised` with the parts `P`.** The statement is that of `thm_cube_amortised_program`. -/
theorem cube_amortised_program : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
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
  refine ⟨2 * C + 16, fun B0 hB0 => ?_⟩
  obtain ⟨K0, h0⟩ := thm_cube_steps_text hB0
  obtain ⟨D, hD, hp⟩ := hC K0
  obtain ⟨K, hK⟩ := h0 D hD C
  refine ⟨|K0| + |K| + (7 * |K0| + 8) * 2 ^ (2 * C + 14), fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := hK n U hn
  have k0 := abs_nonneg K0; have k1 := abs_nonneg K
  have k2 : 0 ≤ (7 * |K0| + 8) * 2 ^ (2 * C + 14) := by positivity
  have k3 : K0 ≤ |K0| + |K| + (7 * |K0| + 8) * 2 ^ (2 * C + 14) := by have := le_abs_self K0; linarith
  refine ⟨Q, q1.trans (mul_le_mul_of_nonneg_right k3 (sq_nonneg _)), q2.trans (mul_le_mul_of_nonneg_right k3 (Real.log_natCast_nonneg _)), ?_⟩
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

/-- With the parts of the library these are the programs of the library, so `cube_program libraryParts` is `thm_cube_program`. -/
theorem library_same : Whole.cubePre libraryParts = RangeLIS.PaperText.Cube.cubePre ∧ Whole.cubeRun libraryParts = RangeLIS.PaperText.Cube.cubeRun ∧
    Whole.cubePreW libraryParts = RangeLIS.PaperText.Cube.cubePreW ∧ Whole.cubeAssignW libraryParts = RangeLIS.PaperText.Cube.cubeAssignW ∧ Whole.cubeRunW libraryParts = RangeLIS.PaperText.Cube.cubeRunW :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `thm_cube_program`, word by word, from `cube_program`. -/
theorem library_statement : type_of% thm_cube_program := cube_program libraryParts

end RangeLIS.PaperText.Cube.Whole
