import RangeLIS.PaperText.CPlanCoins
import RangeLIS.PaperText.CPlanPrices

/-! # `thm:cube-amortised` for one named program, with its steps and without contracts -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps

namespace Cube

variable (c : Par) (hS : 1 ≤ c.S) (Q : ℕ)

/-- The structures of §"The scores", for the price `unitCost c`: the programs `read1`, `event1`, `readA`, `readB`, `event2` (`DScoresShort.lean`, `DScoresLegs.lean`). -/
noncomputable def cubeScores : Scores c.S c.M c.Y (unitCost c) (unitCost c * c.S) (fun D r => unitCost c * (c.S + (r + 1) * (1 + D / c.S))) := theScores hS (le_max_right _ _)

/-- The search trees of the library. -/
noncomputable def cubeDict : Dict c.Y (unitCost c) := treeDict c.Y (le_max_left _ _)

/-- **`Build`**: `planP` (the points from the array, `T₀`, the cuts, the windows, the ranks, the layers, the first scores by `build1` and `build2`, the keys), then all trees by `mkCopy`. -/
noncomputable def cubeBuilder : Builder c Q (cubeScores c hS) (cubeDict c) (lgY c.Y) (buildPrice Q c.M (lgY c.Y) (unitCost c) (planPrice Q (unitCost c) c.M c.Y (unitCost c))) :=
  (planner (theBuild hS (le_max_right _ _)) (cubeDict c) Q hS).builder hS (Nat.succ_pos _) (lgY_ok _)

/-- The state of the program: the random numbers, and then the array, the search trees of the tails at all boundaries, and the stored copies of all blocks with their keys and ages. -/
abbrev CubeState : Type := Array ℕ × TSt c Q (cubeScores c hS) (cubeDict c)

/-- The stored random numbers as a function. -/
def rndOf (x : Array ℕ) (q : Fin Q) : ℕ := x[(q : ℕ)]!

/-- **Preprocessing**: draw the random numbers from the bits `ω`, then build all blocks and all sets of tails. -/
noncomputable def cubePre (ω : Coins c.M Q) (a : Array (Option ℤ)) : Steps (CubeState c hS Q) := do
  let x ← drawS ω (bits c.M)
  let T ← initT (cubeBuilder c hS Q) (rndOf Q x) a
  return (x, T)

/-- **The run**: `t` assignments of the adversary, each with its two events, its builds and its report. The first component is the state, the second the list of the reports. It reads the
random numbers that preprocessing has stored. -/
noncomputable def cubeRun (T : CubeState c hS Q) (adv : List ℕ → ℕ × ℤ) (t : ℕ) : Steps (TSt c Q (cubeScores c hS) (cubeDict c) × List ℕ) :=
  textRun (cubeBuilder c hS Q) (rndOf Q T.1) (4 * c.S * Q + c.S + 2) T.2 adv t

end Cube

/-- Drawing the numbers costs less than the rest of preprocessing. -/
theorem Cube.draw_sum {n l L K0 K q b d w : ℝ} {C : ℕ} (hn : 2 ≤ n) (h1 : 1 / 2 ≤ l) (h2 : l ≤ L) (hb : b ≤ K0 * l ^ 2) (hq : q ≤ K0 * l) (hd : d ≤ b + 3 * q + 2)
    (hw : w ≤ K * n * L ^ (2 * C + 16)) : d + w ≤ (|K0| + |K| + (7 * |K0| + 8) * 2 ^ (2 * C + 14)) * n * L ^ (2 * C + 16) := by
  have k0 := abs_nonneg K0
  have L0 : 0 < L := by linarith
  have a1 : K0 * l ^ 2 ≤ |K0| * L ^ 2 := mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) h2 2) (sq_nonneg _) k0
  have a2 : K0 * l ≤ |K0| * (2 * L ^ 2) := mul_le_mul (le_abs_self _) (by nlinarith) (by linarith) k0
  have a3 : (2 : ℝ) ≤ 8 * L ^ 2 := by nlinarith
  have a4 : d ≤ (7 * |K0| + 8) * L ^ 2 := by linarith
  have one : 1 ≤ 2 ^ (2 * C + 14) * L ^ (2 * C + 14) := by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have P : 0 ≤ L ^ (2 * C + 16) := by positivity
  have a5 : (7 * |K0| + 8) * L ^ 2 ≤ (7 * |K0| + 8) * 2 ^ (2 * C + 14) * n * L ^ (2 * C + 16) := by
    have b1 := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ (7 * |K0| + 8) * L ^ 2)
    have b2 : 0 ≤ (7 * |K0| + 8) * 2 ^ (2 * C + 14) * L ^ (2 * C + 16) := by positivity
    have b3 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ n) b2
    have e1 : (7 * |K0| + 8) * L ^ 2 * (2 ^ (2 * C + 14) * L ^ (2 * C + 14)) = (7 * |K0| + 8) * 2 ^ (2 * C + 14) * L ^ (2 * C + 16) := by ring
    have e2 : n * ((7 * |K0| + 8) * 2 ^ (2 * C + 14) * L ^ (2 * C + 16)) = (7 * |K0| + 8) * 2 ^ (2 * C + 14) * n * L ^ (2 * C + 16) := by ring
    rw [e1] at b1; rw [e2] at b3; linarith
  have a6 : K * n * L ^ (2 * C + 16) ≤ |K| * n * L ^ (2 * C + 16) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) P
  have a7 : 0 ≤ |K0| * n * L ^ (2 * C + 16) := by positivity
  have e : (|K0| + |K| + (7 * |K0| + 8) * 2 ^ (2 * C + 14)) * n * L ^ (2 * C + 16) =
    |K0| * n * L ^ (2 * C + 16) + |K| * n * L ^ (2 * C + 16) + (7 * |K0| + 8) * 2 ^ (2 * C + 14) * n * L ^ (2 * C + 16) := by ring
  rw [e]; linarith

/-- **`thm:cube-amortised`, for one named program, with its steps; no contract is left.** The text (Theorem 1.1 of paper 1, §1): "There is a constant `C` such that for every `B ≥ 1` the following
holds, where the constants in `O(·)` depend on `B` only. … The structure draws `O(log² n)` random bits once, in preprocessing. Consider any initial array, any adversary that chooses every
assignment from the lengths reported so far, and any number `t ≤ n^B` of assignments. With probability at least `1-n^{-B}` all of the following hold. (a) After each of the `t` assignments the
structure reports `LIS(A[1..n])`. (b) Preprocessing takes `O(n log^C(n+U))` time." And (`thm:cube-amortised`) in place of (c): "for every `t' ≤ t` the first `t'` assignments, with their
reports, take at most `t'·O(n^{1/3} log^C(n+U))` time together." Here `B₀` is the text's `B`, `K` is the constant in all `O(·)`, and `Q` is the number of random numbers.

The program: `cubePre` and `cubeRun`, for `c = cubePar n U` (`S = max 2 ⌈n^{1/3}⌉`, `M = S²`). Its parts are the named programs of `CTime*.lean` (probes, `Local`, `External`,
`Event`, tails, trees), `CPlan*.lean` (`Build` without the trees; drawing the numbers) and `DScores*.lean` (the scores). In the same event of probability `≥ 1-n^{-B₀}`:
all `t` reports are right; the two bounds on the steps hold; and after every `t' ≤ t` assignments all stored objects equal their definitions (`RepT`).

**What one step is:** `COST_MODEL.md` of the library. A step is a `tick`, a list operation costs the length of the list, a write into an array one step; the arithmetic and the array reads between two ticks are free. That there are only `O(1)` of them is not a theorem; all
programs are named definitions, and it has to be read off from them. **Not counted:** the adversary and the list of its reports; the parameters `S`, `M`, `n'`, `Q`, `⌈log₂(1600M)⌉` and the cap `4SQ+S+2` for the walk; the array itself, which is the input. As in the whole library,
one step may handle a number of any size, and nothing is said about the memory. **Drawing the random numbers is counted** (`drawS`): the sample space is `Q·⌈log₂(1600M)⌉` single fair bits, and the program reads each of them once. **Differences to the text:** `T₀` is read as in
`lem:static`, but the structure for static range-LIS in it is our own (`Corridor.kerBuild`) and not the cited one. The structures for the scores are the library's variant of those in §"The scores" (`DScores.lean`); with the procedures of the text: `thm_cube_amortised_text`
(`MWhole.lean`). The rows of windows lie in arrays that are written in place, so `externalS` searches before it writes if a point disappears. The cap for the rounds of the walk is a number in the program, and after a round the walk looks up the layer of the pivot (`lookL`).
`External` finds `I` itself from the moved tail. The text's bound for every single assignment (Theorem 1.1 of paper 1, with work in the background) is not claimed here. `noncomputable` in these definitions has two reasons: the constants in the prices are chosen from existence
theorems, and `S = ⌈n^{1/3}⌉` is a real power. Prices are no part of the data. -/
theorem thm_cube_amortised_program : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins c.M Q =>
        let pre := cubePre c hS Q ω a
        let run := cubeRun c hS Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ t' ≤ t, ((run t').cost : ℝ) ≤ t' * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
          RepT c (rndOf Q pre.val.1) (cubeScores c hS) (cubeDict c) (lgY c.Y) (c.true A adv t').1 (run t').val.1 := by
  obtain ⟨C, hC⟩ := cube_prices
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
  have main := h (unitCost c) (unitCost c * c.S) (5 * (unitCost c * c.S)) (planPrice Q (unitCost c) c.M c.Y (unitCost c)) (fun D r => unitCost c * (c.S + (r + 1) * (1 + D / c.S)))
    (le_max_left _ _) (cubeScores c hS) (planner (theBuild hS (le_max_right _ _)) (cubeDict c) Q hS) (Nat.le_mul_of_pos_left _ (by norm_num))
    (fun D r hD h1 h2 => by
      have := Nat.mul_le_mul_left (unitCost c) (plan_layer_price hS h1 (by rw [← hM]; exact h2) (by rw [← hM]; exact (hD.pos hS).2.2))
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
    have d : (pre.cost : ℝ) = ((drawS ω (bits c.M)).cost : ℝ) + ((initT (cubeBuilder c hS Q) (rndOf Q (drawS ω (bits c.M)).val) a).cost : ℕ) := by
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

end RangeLIS.PaperText
