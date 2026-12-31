import RangeLIS.PaperText.DBackSum

/-! # Theorem 1.1 of paper 1 for one named program: every single assignment

The named programs `cubePreW`, `cubeAssignW`, `cubeRunW`, and the theorem `thm_cube_program`. What is trusted for work that is paid in parts is in `RangeLIS/Corridor/Later.lean`; what the
two kinds of pieces of work read is listed in the header of `DBackDefs.lean`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps

namespace Cube

variable (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- **The build for a job**: the points from the tree of the cells, the plan, all trees. -/
noncomputable def cubeRowBuilder : RowBuilder c Q (cubeScores c hS) (cubeDict c) (lgY c.Y) (cubeJobPrice c Q) :=
  rowBuilder (theBuild hS (le_max_right _ _)) (cubeDict c) Q hS (Nat.succ_pos _) (lgY_ok _)

/-- The state: the random numbers, and then the array, the trees of the tails, and for each block the present copy, the tree of its cells and its job. -/
abbrev CubeStateW : Type := Array ℕ × WSt c Q (cubeScores c hS) (cubeDict c)

/-- **Preprocessing**: draw the random numbers from the bits `ω`; build the first copies and the tails (as `cubePre`); make the trees of the cells and order the second copies. -/
noncomputable def cubePreW (ω : Coins c.M Q) (a : Array (Option ℤ)) : Steps (CubeStateW c hS Q) := do
  let x ← drawS ω (bits c.M)
  let T ← initW (cubeBuilder c hS Q) (cubeRowBuilder c hS Q) (rndOf Q x) a
  return (x, T)

/-- **One assignment** `A[h] := y`, `a = (h, y)`, with its report: at most two events, each with its work on the present copies and the rounds of the jobs. -/
noncomputable def cubeAssignW (x : Array ℕ) (a : ℕ × ℤ) (T : WSt c Q (cubeScores c hS) (cubeDict c)) : Steps (WSt c Q (cubeScores c hS) (cubeDict c) × ℕ) :=
  assignW (cubeRowBuilder c hS Q) (rndOf Q x) (4 * c.S * Q + c.S + 2) (cubeBudget c Q) a T

/-- **The run**: `i` assignments of the adversary, each by `cubeAssignW` (`cubeRunW_succ`). The state, and the list of the reports. -/
noncomputable def cubeRunW (T : CubeStateW c hS Q) (adv : List ℕ → ℕ × ℤ) (i : ℕ) : Steps (WSt c Q (cubeScores c hS) (cubeDict c) × List ℕ) :=
  runW (cubeRowBuilder c hS Q) (rndOf Q T.1) (4 * c.S * Q + c.S + 2) (cubeBudget c Q) T.2 adv i

theorem cubeRunW_succ (T : CubeStateW c hS Q) (adv : List ℕ → ℕ × ℤ) (i : ℕ) : cubeRunW c hS Q T adv (i+1) = (do
    let r ← cubeRunW c hS Q T adv i
    let s ← cubeAssignW c hS Q T.1 (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])) := rfl

end Cube

/-- **Theorem 1.1 of paper 1, for one named program, with its steps: every single assignment.** The text: "There is a constant `C` such that for every `B ≥ 1` the following holds, where the constants in
`O(·)` depend on `B` only. … The structure draws `O(log² n)` random bits once, in preprocessing. Consider any initial array, any adversary that chooses every assignment from the lengths
reported so far, and any number `t ≤ n^B` of assignments. With probability at least `1-n^{-B}` all of the following hold. (a) After each of the `t` assignments the structure reports
`LIS(A[1..n])`. (b) Preprocessing takes `O(n log^C(n+U))` time. (c) Every single assignment, with its report, takes `O(n^{1/3} log^C(n+U))` time." Here `B₀` is the text's `B`, `K` the constant in all `O(·)`.

**The program** is that of `thm_cube_amortised_program` with the copies in the background of §"Every single assignment": `cubePreW`, `cubeAssignW` (an assignment with its report) and `cubeRunW`, for
`c = cubePar n U`. In (c), assignment number `i+1` is done from the state after `i` assignments. In the same event of probability `≥ 1-n^{-B₀}` the array, the tails and all present copies equal their
definitions after every assignment (`RepT`, for the history `trueW` with two copies of each block).

It is **one program for all `n`**: the parameters, the budget among them, are expressions in `n`, `U`, `Q`, and their two constants that exist by a theorem do not depend on `n`, `U`, `Q` (`cubeBudget`).

**How it is proved**: `lem:true-history` for `2n'+6t` pairs, the unfinished copies included (`lem_true_history_background`); the invariant of a job (`JobOk`: the piece that is not finished will return
the right copy in at most `g·r` steps, and the log leads from it to the present state) with the counting of `lem:background` (`round_ok`, `outerW_spec`, `innerW_spec`); `eventW_spec`; `runW_spec`.

**Trusted, and not proved**: the cost model (`COST_MODEL.md`), and `Later`: a program can be stopped and resumed if nobody else writes to what it reads or has written, and nobody reads what it has
written before it is finished. **Not counted**: what `thm_cube_amortised_program` lists, and the numbers `cubeBudget`, `rowH c`, `2^(rowH c)`, which are parameters like `S`, `M`, `Q`. The memory of a
copy that is replaced: to give it back costs nothing in the model. Nothing is said about the memory (`thm:space` is another theorem),
and nothing about the unfinished jobs and their logs: that they are right, that no job is late and that no log overflows, all of it on the event of the theorem, is in the lemmas (`runW_spec` with `RepW`, `JobInv.room`), not in this statement.

**Differences to the text.** (1) The log is an array of `M+2` cells that is used as a ring; that it never overflows is proved (`JobInv.room`). (2) The "balanced search tree" with the cells of a block is a tree with `2^h > M`
leaves of fixed shape (the library's `Row`); a change makes a new path. (3) The program has a branch for a job that is late: it is thrown away and a copy is built at once. On the event of the theorem it is never taken
(`innerW_spec`). The text
says that the lengths are right for every budget; this is about the library's program, whose log is a list. Here the log has a fixed array: with a smaller budget it can overflow, which overwrites entries
without a message, so nothing is claimed for smaller budgets. (4) The budget: see `cubeBudget`; its constant exists by a theorem and is not displayed. (5) `C` is not `46` but a number from an existence
theorem. (6) The order itself begins the build, without paying for it; the text begins it in the next round. (7) A logged local event keeps one root of the tails and not two, because it does not change the
profile before its block. And the differences of `thm_cube_amortised_program`. -/
theorem thm_cube_program : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins c.M Q =>
        let pre := cubePreW c hS Q ω a
        let run := cubeRunW c hS Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, ((cubeAssignW c hS Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ i ≤ t, RepT c (rndOf Q pre.val.1) (cubeScores c hS) (cubeDict c) (lgY c.Y) (c.trueW A adv i).1.toSkel (run i).val.1.main := by
  obtain ⟨C, hC⟩ := cube_prices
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
  have hg := cube_budget_ok c Q hS
  have hB : ∀ D' r, IsScale c.S c.M D' → 2 * c.S ≤ D' → r * D' ≤ c.M → unitCost c * (c.S + (r + 1) * (1 + D' / c.S)) ≤ 5 * (unitCost c * c.S) := fun D' r hD' h1 h2 => by
    have := Nat.mul_le_mul_left (unitCost c) (plan_layer_price hS h1 h2 (hD'.pos hS).2.2)
    exact this.trans (le_of_eq (by ring))
  obtain ⟨p1, p2⟩ := initW_spec (χ := rndOf Q (drawS ω (bits c.M)).val) (cubeBuilder c hS Q) (cubeRowBuilder c hS Q) hg hS hA ha
  obtain ⟨w1, w2⟩ := runW_spec (B := 5 * (unitCost c * c.S)) hS2 (Nat.succ_pos _) (lgY_ok _) (Nat.le_mul_of_pos_left _ (by norm_num)) hB hg (cubeRowBuilder c hS Q) hA hadv hω p1
  have T := true_right (c := c) hS2 hA hadv t
  obtain ⟨-, -, -, -, t2⟩ := trueW_inv hS2 hA hadv t
  intro pre run
  have rt : (run t).val.2 = (c.true A adv t).2 := (w1 t le_rfl).2.trans t2
  refine ⟨by rw [rt]; exact ⟨T.1, T.2.2.2⟩, ?_, fun i hi => ?_, fun i hi => (w1 i hi).1.main⟩
  · have d : (pre.cost : ℝ) = ((drawS ω (bits c.M)).cost : ℝ) + ((initW (cubeBuilder c hS Q) (cubeRowBuilder c hS Q) (rndOf Q (drawS ω (bits c.M)).val) a).cost : ℕ) := by
      rw [← Nat.cast_add]; simp only [pre, cubePreW, cost_bind, cost_pure, add_zero]
    rw [d]
    exact pre_sum hn hD q1 q2 r1 r3 (drawS_spec ω).2 p2
  · exact assign_sum hn hD q2 r1 r3 (w2 i hi)

end RangeLIS.PaperText
