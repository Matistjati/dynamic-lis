import RangeLIS.PaperText.SweepSpace
import RangeLIS.PaperText.SingleCube

/-!
# cor:single for `thm:space`, for one program that computes its numbers

| text | Lean |
|---|---|
| what is said of a structure `E` with the random numbers `tape`, and `c` steps for its numbers | `SpaceSays` |
| all numbers, from `n` and `q` | `spaceT` |
| cor:single for `thm:space` | `thm_space_single_uniform` |

`thm_space_single` gets `T`, `R`, `w`.  Here `spaceT` computes them, the limit for the walk, and the powers of two for the random ranks, with counted steps; the steps are added to preprocessing and to the memory.
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform
open RangeLIS.PaperText.XGap (Edit)
open DynLIS.CubeOuter DirectLIS
open RangeLIS.Headline (prob prob_mono)

-- Without this Lean unfolds the numbers.
attribute [local irreducible] Shared.width side repetitions O6.fuelOf

/-- **What cor:single says for `thm:space`**, for a structure `E` for arrays with `R` random words of `w` bits, read by `tape`, whose numbers took `c` steps.  For lists of at most `n` places and `t ≤ n^a` operations (insertions, deletions, assignments, operations that empty a place) of an adversary that sees the reports, with probability
at least `1 - n^{-e}`:

* all reports are right;
* preprocessing takes at most `K n log^53(n+U)` steps, with `c` and one step for every random bit;
* **every single operation** takes at most `K n^{1/3} log^53(n+U)` steps;
* **memory** (`mem`) is at most `K n log^53(n+U)` words, between the operations and after every assignment inside one.  The sum is `cubeMemory` (`w R`, the steps of `start`, and the ledger), the new array, the tree with what the operation writes (`extra`), and `c`, which is at least the number of stored parameters.  `Space.Recent`: this counts
  all that `E` stores.

For `E = cubeSpace T (T²) R`, `tape = ranks T (T²)` and `c = 0` this is `thm_space_single` (`says_old`). -/
def SpaceSays (a e : ℕ) (K : ℝ) (n U c : ℕ) {T R w : ℕ} (E : ChainOps (Space.State (Slow.Chain Words.BlockT)) (T ^ 2) R) (tape : (Fin R → Fin (2 ^ w)) → Tape (Shared.Scale (T ^ 2)) R) : Prop :=
  ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
  ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t ≤ n ^ a,
    1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
      let ω := tape words
      let pre := Sweep.Whole.preS E ω n U xs
      let B := GapSpace.stepB E ω
      let reports := (Sweep.Whole.runR U B pre.val adv t).val.2
      let c' := some (Gap.bot U) :: (Sweep.cellsOf pre.val.1).map fun o => some (Gap.fill U o)
      let pol := GapSpace.polOf (Gap.advB U (Sweep.Whole.advR pre.val.1 adv))
      let W₀ := (E.start (U + 1) ω c').val
      (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
      ((w * R + pre.cost + c : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 53 ∧
      (∀ i < t, (Sweep.Whole.ct U B pre.val adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 53) ∧
      let state := fun i => (Sweep.Whole.runR U B pre.val adv i).val.1
      let as := fun i => Gap.inner U ((Sweep.editT (state i).1 (Sweep.Whole.ed U B pre.val adv i)).val.2.map GapList.up)
      let mem := fun W (extra : ℕ) => ∃ s' ≤ t * Sweep.sizeW n, W = (Space.reached E pol ω s' W₀ []).1 ∧
        ((w * R + (E.start (U + 1) ω c').cost + (Space.ledger E pol ω s' W₀ [] ⟨0, 0, 0⟩).total + (Sweep.sizeW n + 2) + extra + c : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 53 ∧
        Space.Recent (cubeSlow T (T ^ 2) R) E pol ω (U + 1) c' s'
      (∀ i ≤ t, mem (state i).2 (Sweep.Whole.store (state i).1)) ∧
      ∀ i < t, ∀ k ≤ (as i).length, mem (Gap.seqS B ((as i).take k) (state i).2 0).val.1 (Sweep.Whole.store (state i).1 + (Sweep.editT (state i).1 (Sweep.Whole.ed U B pre.val adv i)).cost + (2 * (as i).length + 2))

/-- `thm_space_single`, with `c = 0`. -/
theorem says_old (a e : ℕ) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → let T := side (Sweep.sizeW n + 1 + 3)
    let R := repetitions (Sweep.sizeW n + 1 + 3) (2 * (a + 1) + 8 + e)
    SpaceSays a e K n U 0 (cubeSpace T (T ^ 2) R) (DynLIS.Headline.ranks (w := Shared.width T (T ^ 2)) T (T ^ 2)) := thm_space_single a e

/-- More steps for the numbers. -/
theorem SpaceSays.more {a e n U c : ℕ} {K K₂ : ℝ} {T R w : ℕ} {E : ChainOps (Space.State (Slow.Chain Words.BlockT)) (T ^ 2) R} {tape : (Fin R → Fin (2 ^ w)) → Tape (Shared.Scale (T ^ 2)) R}
    (h : SpaceSays a e K n U 0 E tape) (h2 : 0 ≤ K₂) (hL : 0 ≤ Real.log ((n : ℝ) + U)) (hc : (c : ℝ) ≤ K₂ * n * Real.log (n + U) ^ 53) : SpaceSays a e (K + K₂) n U c E tape := by
  obtain ⟨h0, h⟩ := h
  have add : ∀ x : ℕ, ((x + 0 : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 53 → ((x + c : ℕ) : ℝ) ≤ (K + K₂) * n * Real.log (n + U) ^ 53 := fun x hx => by
    rw [Nat.add_zero] at hx
    rw [Nat.cast_add]
    exact (add_le_add hx hc).trans_eq (by ring)
  refine ⟨h0.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), fun xs hx hU adv hadv t ht => (h xs hx hU adv hadv t ht).trans (prob_mono fun words _ hw => ?_)⟩
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  refine ⟨w1, add _ w2, fun i hi => (w3 i hi).trans (by gcongr; linarith), fun i hi => ?_, fun i hi k hk => ?_⟩
  · obtain ⟨s, s1, s2, s3, s4⟩ := w4 i hi
    exact ⟨s, s1, s2, add _ s3, s4⟩
  · obtain ⟨s, s1, s2, s3, s4⟩ := w5 i hi k hk
    exact ⟨s, s1, s2, add _ s3, s4⟩

/-- **All numbers**, from `n` and `q`: the number of positions, and `spaceN` for the array of that size. -/
def spaceT (q n : ℕ) : Steps SpaceNums := do
  let s ← Sweep.sizeT n
  spaceN q (s + 1)

theorem spaceT_spec (q n : ℕ) : (spaceT q n).val = stdK q (Sweep.sizeW n + 1) ∧ (spaceT q n).cost ≤ 40 * Sweep.sizeW n + 3 * n + 549 ∧ (stdK q (Sweep.sizeW n + 1)).cells ≤ (spaceT q n).cost := by
  obtain ⟨h1, h2⟩ := Sweep.sizeT_spec n
  obtain ⟨a1, a2, a3⟩ := spaceN_spec q (Sweep.sizeW n + 1)
  have c : (spaceT q n).cost = (Sweep.sizeT n).cost + (spaceN q (Sweep.sizeW n + 1)).cost := by simp only [spaceT, cost_bind, h1]
  exact ⟨by simp only [spaceT, val_bind, h1, a1], by omega, by omega⟩

theorem spaceT_cost (q U : ℕ) {n : ℕ} (hn : 2 ≤ n) : ((spaceT q n).cost : ℝ) ≤ 2 ^ 74 * n * Real.log (n + U) ^ 53 := by
  have h1 : ((spaceT q n).cost : ℝ) ≤ 40 * Sweep.sizeW n + 3 * n + 549 := by exact_mod_cast (spaceT_spec q n).2.1
  have h2 := Sweep.Whole.size_log hn U
  have L1 := Sweep.Whole.log_half hn U
  have p1 := Sweep.Whole.up_log L1 (Nat.zero_le 53)
  have p2 := Sweep.Whole.up_log L1 (show 2 ≤ 53 by norm_num)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log ((n : ℝ) + U)
  have L0 : 0 ≤ L := by linarith
  have X0 : 0 ≤ L ^ 53 := pow_nonneg L0 53
  calc _ ≤ 40 * (28800 * L ^ 2 * n) + 278 * n * L ^ 0 := by rw [pow_zero]; linarith
    _ ≤ 40 * (28800 * (2 ^ (53 - 2) * L ^ 53) * n) + 278 * n * (2 ^ (53 - 0) * L ^ 53) := by gcongr
    _ = (40 * 28800 * 2 ^ 51 + 278 * 2 ^ 53) * (n * L ^ 53) := by ring
    _ ≤ 2 ^ 74 * (n * L ^ 53) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by linarith) X0)
    _ = _ := by ring

/-- The stored numbers do what the given ones do. -/
theorem SpaceSays.stored {a e n U c : ℕ} {K : ℝ} {k : SpaceNums} (f : k.Fits) (h : SpaceSays a e K n U c (cubeSpace k.T (k.T ^ 2) k.R) (DynLIS.Headline.ranks (w := k.w) k.T (k.T ^ 2))) :
    SpaceSays a e K n U c (spaceK k) (tapeK k) := by
  rw [spaceK_eq f, funext (tapeK_eq f)]
  exact h

/-- **cor:single for `thm:space`, for one program that computes its numbers.** `SpaceSays` spells out what it says; it is `thm_space_single` with the steps of `spaceT` added to preprocessing and to the memory.  The program is `spaceT q n`, and then the structure `spaceK k`, `tapeK k`, which reads the numbers `k`.  It gets `n`, `U`, the list, the
random words, and one natural number `q`, which depends on `a` and `e` only. -/
theorem thm_space_single_uniform (a e : ℕ) : ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, 2 ≤ n → let k := (spaceT q n).val
    SpaceSays a e K n U (spaceT q n).cost (spaceK k) (tapeK k) := by
  obtain ⟨K, h⟩ := says_old a e
  refine ⟨2 * (a + 1) + 8 + e, K + 2 ^ 74, fun n U hn => ?_⟩
  have h := h n U hn
  intro k
  have hk : k = stdK (2 * (a + 1) + 8 + e) (Sweep.sizeW n + 1) := (spaceT_spec _ n).1
  have e1 : k.T = side (Sweep.sizeW n + 1 + 3) := by rw [hk]; rfl
  have e2 : k.R = repetitions (Sweep.sizeW n + 1 + 3) (2 * (a + 1) + 8 + e) := by rw [hk]; rfl
  have e3 : k.w = Shared.width k.T (k.T ^ 2) := by rw [hk]; rfl
  have f : k.Fits := hk ▸ stdK_fits _ _
  dsimp only at h
  rw [← e1, ← e2, ← e3] at h
  exact ((h.more (by positivity) (by have := Sweep.Whole.log_half hn U; linarith) (spaceT_cost _ U hn))).stored f

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_space_single_uniform
