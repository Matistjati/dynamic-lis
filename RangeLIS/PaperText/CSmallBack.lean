import RangeLIS.PaperText.CSmallBackGood

/-!
# The numbers that the program for Theorem 1.1 of paper 1 stores are small

`cubeW_stored_all`: every outcome of the random bits, every number `t` of assignments.  **`cubeW_stored_small`**: the bound `(n+U+2)^c'` for `t ≤ n^B`, in one theorem with `thm_cube_program`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText

open RangeLIS.PaperText Steps DynLIS.CubeBlock Background Finset

namespace Cube

/-- **All whole states of a run of `cubeRunW`**: the state `T` after preprocessing, and the state after every single event of the first `t` assignments (an assignment to a cell that is not empty has two events, a deletion and an insertion).  The parameters are those of `cubeRunW`. -/
noncomputable def cubeStatesW (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (T : CubeStateW c hS Q) (adv : List ℕ → ℕ × ℤ) (t : ℕ) : List (WSt c Q (cubeScores c hS) (cubeDict c)) :=
  Sizes.statesW (rndOf Q T.1) (4 * c.S * Q + c.S + 2) (cubeBudget c Q) T.2 adv t

/-- The states after `i ≤ t` assignments are among them; `i = 0` is the state after preprocessing. -/
theorem cubeStatesW_run (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (T : CubeStateW c hS Q) (adv : List ℕ → ℕ × ℤ) {i t : ℕ} (h : i ≤ t) : (cubeRunW c hS Q T adv i).val.1 ∈ cubeStatesW c hS Q T adv t :=
  Sizes.statesW_run _ _ _ _ _ h

namespace Sizes

/-- **From the invariant to the list**, with a bound `D` for the numbers `unpaid`, for any `B ≥ (n+U+Q+2t+2)^16`. -/
theorem stateW_of {B n U Q t : ℕ} (hn : 2 ≤ n) (hB : (n + U + Q + 2 * t + 2) ^ 16 ≤ B) {A : Arr} (hA : Small n U A) (ω : Coins (cubePar n U).M Q) {T : WSt (cubePar n U) Q (cubeScores (cubePar n U) (cubePar_one n U)) (cubeDict (cubePar n U))}
    (hT : KeptW (2 * ((cubePar n U).M + (cubePar n U).Y) + Q + 3) (2 * t) A T) {D : ℕ∞} (hD : ∀ j, 1 ≤ j → j ≤ (cubePar n U).n' → (T.jb[j]!.cur.unpaid : ℕ∞) ≤ D) :
    stateW B D (cubePar n U) (cubePar_one n U) Q ((drawS ω (bits (cubePar n U).M)).val, T) := by
  have hs : (cubePar n U).S ≤ n := par_le hn
  have hSM : (cubePar n U).S ≤ (cubePar n U).M := Nat.le_self_pow (by norm_num) _
  generalize hx' : n + U + Q + 2 * t + 2 = x at hB
  have hx : 4 ≤ x := by omega
  have hM : (cubePar n U).M ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hY : (cubePar n U).Y ≤ 2 * x ^ 2 :=
    calc (2 * U + 1) * (n + 1) ≤ (2 * x) * x := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have sq : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) _
  have x16 : x ≤ x ^ 16 := Nat.le_self_pow (by norm_num) _
  have r := (enough_x (M := (cubePar n U).M) (b := 2 * ((cubePar n U).M + (cubePar n U).Y) + Q + 3) (g := 2 * t) hx hM (by omega) (by omega)).mono hB
  refine ⟨fun z hz => ?_, r.wst (by omega) (by unfold qq; omega) (by change U ≤ _; omega) hA hT hD⟩
  have h3 := draw_le (Nat.pos_of_ne_zero (by change (cubePar n U).S ^ 2 ≠ 0; have := cubePar_one n U; positivity)) ω z hz
  have h4 : 3200 * x ^ 2 ≤ x ^ 16 :=
    calc _ ≤ x ^ 14 * x ^ 2 := Nat.mul_le_mul_right _ ((by norm_num : 3200 ≤ 4 ^ 14).trans (Nat.pow_le_pow_left hx 14))
      _ = _ := by rw [← pow_add]
  exact h3.trans (((Nat.mul_le_mul_left _ hM).trans h4).trans hB)

/-- The invariant for all whole states of a run of `cubeRunW`. -/
theorem runW_kept {n U Q : ℕ} {A : Arr} (hA : Small n U A) {a : Array (Option ℤ)} (ha : Cells (cubePar n U) A a) (h0 : ∀ v, a[0]! = some v → |v| ≤ U) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv n U adv) (ω : Coins (cubePar n U).M Q) (t : ℕ) :
    ∀ T ∈ cubeStatesW (cubePar n U) (cubePar_one n U) Q (cubePreW (cubePar n U) (cubePar_one n U) Q ω a).val adv t, ∃ A', Small n U A' ∧ KeptW (2 * ((cubePar n U).M + (cubePar n U).Y) + Q + 3) (2 * t) A' T :=
  statesW_kept (c := cubePar n U) hA (by omega) (by omega) (le_max_left _ _) _ _ _ hadv (initW_kept (hS := cubePar_one n U) hA ha h0 (le_max_left _ _) (by omega) (by omega) _) t

/-- The exponent for the numbers: `Q ≤ kn` and `t ≤ n^β`. -/
theorem expo {n U Q t k β : ℕ} (hn : 2 ≤ n) (hQ : Q ≤ k * n) (ht : t ≤ n ^ β) : (n + U + Q + 2 * t + 2) ^ 16 ≤ (n + U + 2) ^ (16 * (k + β + 2)) := by
  generalize hx : n + U + 2 = x
  have x4 : 4 ≤ x := by omega
  have x1 : 1 ≤ x := by omega
  have a1 : k * n ≤ x ^ (k + β + 1) :=
    calc k * n ≤ x ^ k * x := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega) k)) (by omega)
      _ = x ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right x1 (by omega)
  have a2 : t ≤ x ^ (k + β + 1) := (ht.trans (Nat.pow_le_pow_left (by omega) β)).trans (Nat.pow_le_pow_right x1 (by omega))
  have a3 : x ≤ x ^ (k + β + 1) := Nat.le_self_pow (by omega) x
  have a4 : 4 * x ^ (k + β + 1) ≤ x ^ (k + β + 2) := by rw [pow_succ x (k + β + 1), Nat.mul_comm]; exact Nat.mul_le_mul_left _ x4
  calc (n + U + Q + 2 * t + 2) ^ 16 ≤ (x ^ (k + β + 2)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- The exponent for `unpaid`: the budget is at most `G·log^e(n+U)`. -/
theorem expo_unpaid {n U g e : ℕ} {G : ℝ} (hn : 2 ≤ n) (hg : (g : ℝ) ≤ G * Real.log (n + U) ^ e) : g * ((cubePar n U).M + 1) ≤ (n + U + 2) ^ (⌈G⌉₊ + e + 2) := by
  have hs : (cubePar n U).S ≤ n := par_le hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have L0 : 0 ≤ Real.log (n + U) := Real.log_nonneg (by linarith)
  have L1 : Real.log (n + U) ≤ ((n + U + 2 : ℕ) : ℝ) := (Real.log_le_self (by linarith)).trans (by push_cast; linarith)
  have g1 : g ≤ ⌈G⌉₊ * (n + U + 2) ^ e := by
    have : (g : ℝ) ≤ (⌈G⌉₊ : ℝ) * ((n + U + 2 : ℕ) : ℝ) ^ e := hg.trans (mul_le_mul (Nat.le_ceil G) (pow_le_pow_left₀ L0 L1 e) (pow_nonneg L0 e) (Nat.cast_nonneg _))
    exact_mod_cast this
  generalize ⌈G⌉₊ = k at g1 ⊢
  have g2 : k ≤ (n + U + 2) ^ k := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega) k)
  have g3 : (cubePar n U).M + 1 ≤ (n + U + 2) ^ 2 := by
    have : (cubePar n U).M ≤ n ^ 2 := Nat.pow_le_pow_left hs 2
    have : (n + U + 2) ^ 2 = n ^ 2 + (2 * n * (U + 2) + (U + 2) ^ 2) := by ring
    have : 1 ≤ (U + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  calc g * ((cubePar n U).M + 1) ≤ ((n + U + 2) ^ k * (n + U + 2) ^ e) * (n + U + 2) ^ 2 := Nat.mul_le_mul (g1.trans (Nat.mul_le_mul_right _ g2)) g3
    _ = _ := by rw [← pow_add, ← pow_add]

end Sizes

end Cube

open RangeLIS.PaperText.Cube

/-- **All numbers that `cubePreW` and `cubeRunW` store, but for the numbers `unpaid`, are at most `(n+U+Q+2t+2)^16`**, after preprocessing and after every single event of `t` assignments, for **every** outcome `ω` of the random bits, every array with values up to `U`, every legal adversary, and every `t`.
What "all numbers" means is `Sizes.stateW` (`CSmallBackWords.lean`); `⊤` is "no condition" for `unpaid`.  The hypothesis on `a[0]` is as in `cube_stored_small`.

**Why `t` is in the bound.**  The number `len` of entries of a log, and the ages, are at most the number of events, which is at most `2t`.  On the event of `thm_cube_program` `len` is at most `M+1` and the age of a present copy at most `S`, but with bad random bits a job could be late; then the log could overflow and entries could be
read twice, so the counter `cnt` of a job does not bound the age of its copy.  (Whether this can happen at all is open; nothing is written outside of the array of the log.) -/
theorem cubeW_stored_all (n U Q : ℕ) (hn : 2 ≤ n) :
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → (∀ v, a[0]! = some v → |v| ≤ U) → ∀ adv, IsAdv n U adv → ∀ (ω : Coins c.M Q) (t : ℕ),
      let pre := (cubePreW c hS Q ω a).val
      ∀ T ∈ cubeStatesW c hS Q pre adv t, Sizes.stateW ((n + U + Q + 2 * t + 2) ^ 16) ⊤ c hS Q (pre.1, T) := by
  intro c hS A hA a ha h0 adv hadv ω t pre T hT
  obtain ⟨A', g1, g2⟩ := Sizes.runW_kept hA ha h0 hadv ω t T hT
  exact Sizes.stateW_of hn le_rfl g1 ω g2 fun _ _ _ => le_top

/-- **The numbers that the program for Theorem 1.1 of paper 1 stores have `O(log(n+U))` bits.**  For every `B₀` (the text's `B`) there is one exponent `c'` such that for all `n ≥ 2`, `U`, and every number `t ≤ n^B₀` of assignments, with `Q` as in `thm_cube_program`:

1. **for every outcome of the random bits** all numbers in the state, but for `unpaid`, are at most `(n+U+2)^c'` (`cubeW_stored_all`);
2. **with probability at least `1-n^{-B₀}`** all that `thm_cube_program` says holds (the reports, the time of preprocessing, the time of every single assignment, the stored tails and copies), **and** all numbers in the state, `unpaid` included, are at most `(n+U+2)^c'`.

"In the state" is: in all whole states `cubeStatesW`, that is after preprocessing and after every single event of the `t` assignments, also between the deletion and the insertion of one assignment.  What "all numbers" means is `Sizes.stateW` (`CSmallBackWords.lean`).

**The event in 2 is the event of `thm_cube_program`**: the first four parts are word for word those of `thm_cube_program`, with the same `C` and `K`, and its proof is repeated here; both are proved on `AllCovW` (the pivots cover all point sets of the true history, the unfinished copies included).  So one theorem gives sizes, reports and times
together, without a union bound.  (The only difference: here there is the hypothesis on `a[0]`.)

**`unpaid`** is a number of the cost model: the steps of a piece of work that are not paid yet.  A machine does not have it; it keeps a stopped program, and the program only asks whether it is finished.  Here it is at most `cubeBudget·(M+1)`, from the invariant of a job.  For outcomes outside of the event a bound for it is **open**:
the prices of the operations are proved for right copies only.

**The hypothesis on `a[0]`**: as in `cube_stored_small`, a value in cell `0` stays in the state.  By reading, this program does not read the cell either; `Sizes.cell0` is only about `cubePre` and `cubeRun`.

**Not in the statement**: numbers that exist only inside of one event or of preprocessing; **the part of an unfinished copy that the machine has at a moment**, with the numbers of the stopped program (the condition is for the copy that the work will return); the lengths of lists and arrays (the array of a log has `M+2` cells, all others are
open, as in `cube_stored_small`); and the parameters, the budget `cubeBudget` among them (that it is small: `Sizes.expo_unpaid`). -/
theorem cubeW_stored_small : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ (K : ℝ) (c' : ℕ), ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → (∀ v, a[0]! = some v → |v| ≤ U) → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      (∀ ω : Coins c.M Q, let pre := (cubePreW c hS Q ω a).val
        ∀ T ∈ cubeStatesW c hS Q pre adv t, Sizes.stateW ((n + U + 2) ^ c') ⊤ c hS Q (pre.1, T)) ∧
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins c.M Q =>
        let pre := cubePreW c hS Q ω a
        let run := cubeRunW c hS Q pre.val adv
        (((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, ((cubeAssignW c hS Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ i ≤ t, RepT c (rndOf Q pre.val.1) (cubeScores c hS) (cubeDict c) (lgY c.Y) (c.trueW A adv i).1.toSkel (run i).val.1.main) ∧
        ∀ T ∈ cubeStatesW c hS Q pre.val adv t, Sizes.stateW ((n + U + 2) ^ c') (((n + U + 2) ^ c' : ℕ) : ℕ∞) c hS Q (pre.val.1, T) := by
  obtain ⟨C, hC⟩ := cube_prices
  refine ⟨2 * C + 16, fun B0 hB0 => ?_⟩
  obtain ⟨K0, h0⟩ := error_bound (show (1 : ℝ) ≤ B0 + 1 by linarith)
  obtain ⟨D, hD, hp⟩ := hC K0
  refine ⟨cubeC K0 D C, 16 * (⌈|K0|⌉₊ + ⌈B0⌉₊ + 2) + (⌈budgetC K0 D C⌉₊ + (2 * C + 6) + 2), fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := h0 n U hn
  have kC := cubeC_ge K0 hD C
  refine ⟨Q, q1.trans (mul_le_mul_of_nonneg_right kC (sq_nonneg _)), q2.trans (mul_le_mul_of_nonneg_right kC (Real.log_natCast_nonneg _)), ?_⟩
  intro c hS A hA a ha a0 adv hadv t ht
  obtain ⟨r1, r2, r3⟩ := hp n U Q hn q2
  have hS2 : 2 ≤ c.S := (cubePar_S (U := U) hn).1
  -- the exponent
  have x1 : 1 ≤ n + U + 2 := by omega
  have hQ : Q ≤ ⌈|K0|⌉₊ * n := by
    have l3 : (Q : ℝ) ≤ ⌈|K0|⌉₊ * n := q2.trans ((mul_le_mul_of_nonneg_right (le_abs_self K0) (Real.log_natCast_nonneg n)).trans (mul_le_mul (Nat.le_ceil _) (Real.log_le_self (Nat.cast_nonneg n)) (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)))
    exact_mod_cast l3
  have ht' : t ≤ n ^ ⌈B0⌉₊ := by
    have : (t : ℝ) ≤ (n : ℝ) ^ (⌈B0⌉₊ : ℝ) := ht.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (Nat.le_ceil B0))
    rw [Real.rpow_natCast] at this; exact_mod_cast this
  have big := (Sizes.expo (U := U) hn hQ ht').trans (Nat.pow_le_pow_right x1 (Nat.le_add_right _ (⌈budgetC K0 D C⌉₊ + (2 * C + 6) + 2)))
  have bigU := (Sizes.expo_unpaid (U := U) hn (cube_budget_le (U := U) hn hD q2 r1 r3)).trans (Nat.pow_le_pow_right x1 (Nat.le_add_left _ (16 * (⌈|K0|⌉₊ + ⌈B0⌉₊ + 2))))
  generalize 16 * (⌈|K0|⌉₊ + ⌈B0⌉₊ + 2) + (⌈budgetC K0 D C⌉₊ + (2 * C + 6) + 2) = c' at big bigU ⊢
  refine ⟨fun ω => ?_, ?_⟩
  · intro pre T hT
    obtain ⟨A', g1, g2⟩ := Sizes.runW_kept hA ha a0 hadv ω t T hT
    exact Sizes.stateW_of hn big g1 ω g2 fun _ _ _ => le_top
  -- from here on as in the proof of `thm_cube_program`
  have H := lem_true_history_background (c := c) hS2 hA hadv t Q
  refine le_trans (error_twice hn (h t (ht.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))))) (H.trans ?_)
  rw [← Pr_equiv (coinsEquiv c.M Q)]
  refine Pr_mono fun ω hω => ?_
  have e : (fun q : Fin Q => ((coinsEquiv c.M Q ω q : Fin (2 ^ bits c.M)) : ℕ)) = rndOf Q (drawS ω (bits c.M)).val := funext fun q => ((drawS_spec ω).1 q).symm
  rw [e] at hω
  have hg := cube_budget_ok c Q hS
  have hB : ∀ D' r, IsScale c.S c.M D' → 2 * c.S ≤ D' → r * D' ≤ c.M → unitCost c * (c.S + (r + 1) * (1 + D' / c.S)) ≤ 5 * (unitCost c * c.S) := fun D' r hD' h1 h2 => by
    have := Nat.mul_le_mul_left (unitCost c) (plan_layer_price hS h1 h2 (hD'.pos hS).2.2)
    exact this.trans (le_of_eq (by ring))
  have hB1 : unitCost c * c.S ≤ 5 * (unitCost c * c.S) := Nat.le_mul_of_pos_left _ (by norm_num)
  obtain ⟨p1, p2⟩ := initW_spec (χ := rndOf Q (drawS ω (bits c.M)).val) (cubeBuilder c hS Q) (cubeRowBuilder c hS Q) hg hS hA ha
  obtain ⟨w1, w2⟩ := runW_spec (B := 5 * (unitCost c * c.S)) hS2 (Nat.succ_pos _) (lgY_ok _) hB1 hB hg (cubeRowBuilder c hS Q) hA hadv hω p1
  have T := true_right (c := c) hS2 hA hadv t
  obtain ⟨-, -, -, -, t2⟩ := trueW_inv hS2 hA hadv t
  intro pre run
  have rt : (run t).val.2 = (c.true A adv t).2 := (w1 t le_rfl).2.trans t2
  refine ⟨⟨by rw [rt]; exact ⟨T.1, T.2.2.2⟩, ?_, fun i hi => ?_, fun i hi => (w1 i hi).1.main⟩, fun T hT => ?_⟩
  · have d : (pre.cost : ℝ) = ((drawS ω (bits c.M)).cost : ℝ) + ((initW (cubeBuilder c hS Q) (cubeRowBuilder c hS Q) (rndOf Q (drawS ω (bits c.M)).val) a).cost : ℕ) := by
      rw [← Nat.cast_add]; simp only [pre, cubePreW, cost_bind, cost_pure, add_zero]
    rw [d]
    exact pre_sum hn hD q1 q2 r1 r3 (drawS_spec ω).2 p2
  · exact assign_sum hn hD q2 r1 r3 (w2 i hi)
  · obtain ⟨A', g1, g2⟩ := Sizes.runW_kept hA ha a0 hadv ω t T hT
    obtain ⟨s, R⟩ := Sizes.states_rep hS2 hB1 hB hg hA hadv p1 t hω T hT
    exact Sizes.stateW_of hn big g1 ω g2 fun j j1 j2 => by exact_mod_cast (Sizes.unpaid_le (R.jb j j1 j2)).trans bigU

end RangeLIS.PaperText
