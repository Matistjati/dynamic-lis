import RangeLIS.PaperText.YGap
import RangeLIS.PaperText.MSizeBack

/-!
# The numbers that the programs of `thm_cube_empty` and `thm_cube_amortised_empty` store

They are those of the old programs for `n+1`, `U+1`, the new array included (all its values, `⊥` too, are at most `U+1` in absolute value). **There is no hypothesis on cell 0 here**: the program makes the array itself, and cell 0 is empty.
What "all numbers" means, and what is left out, is written at `cubeT_stored_events` (`MSize.lean`) and `cubeTW_stored_small` (`MSizeBack.lean`): not in the statements are numbers that exist only inside of one event or of
preprocessing, the part of an unfinished copy that exists at a moment, and lengths of lists and arrays. -/

set_option autoImplicit false
set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps

theorem Cube.Gap.cell_zero {n U : ℕ} {A : Arr} {a : Array (Option ℤ)} (ha : Cells (cubePar n U) A a) :
    ∀ v, (Gap.frontS U n a).val[0]! = some v → |v| ≤ ((U + 1 : ℕ) : ℤ) := fun v h => by rw [(Gap.frontS_spec (U := U) ha).2.2] at h; exact nomatch h

/-- **The amortised program**: all stored numbers are at most `(n+U+Q+4)^16`, after `t` assignments and after every single event of the next one, for **every** outcome of the random bits. In `thm_cube_amortised_empty` `Q ≤ K log n`, so these
are `O(log(n+U))` bits. -/
theorem cube_empty_stored_events (n U Q : ℕ) (hn : 2 ≤ n) :
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdvE n U adv → ∀ (ω : Coins (Gap.par n U).M Q) (t : ℕ),
      let pre := (Gap.pre partsT n U Q ω a).val
      Whole.Sizes.state ((n + U + Q + 4) ^ 16) (Gap.par n U) (Gap.par_one n U) Q (pre.1, (Gap.run partsT n U Q pre adv t).val.1) ∧
      ∀ T ∈ Whole.Sizes.cubeEvents (Gap.par n U) (Gap.par_one n U) Q pre (Gap.advF U adv) t, Whole.Sizes.state ((n + U + Q + 4) ^ 16) (Gap.par n U) (Gap.par_one n U) Q (pre.1, T) := by
  intro A hA a ha adv hadv ω t pre
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ha
  have e : n + 1 + (U + 1) + Q + 2 = n + U + Q + 4 := by omega
  have h1 := cubeT_stored_small (n + 1) (U + 1) Q (by omega) _ (Gap.front_small hA) _ f1 (Gap.cell_zero ha) _ (Gap.advF_ok hadv) ω t
  have h2 := cubeT_stored_events (n + 1) (U + 1) Q (by omega) _ (Gap.front_small hA) _ f1 (Gap.cell_zero ha) _ (Gap.advF_ok hadv) ω t
  rw [e] at h1 h2
  have p : pre = (Whole.cubePre partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).val := by change (Gap.pre partsT n U Q ω a).val = _; rw [Gap.pre, val_bind]
  refine ⟨?_, fun T hT => ?_⟩
  · rw [(Gap.run_eq partsT n U Q pre adv t).1, p]; exact h1
  · rw [p] at hT ⊢; exact h2 T hT

/-- **`thm_cube_empty` with the size of the stored numbers.** (1) For every outcome of the random bits all stored numbers, but for the numbers `unpaid` of the cost model, are at most `(n+U+4)^c'`, in all whole states: after preprocessing and after
every single event of the `t` assignments. (2) With probability at least `1-n^{-B₀}` all that `thm_cube_empty` says holds, and all numbers in these states, `unpaid` included, are at most `(n+U+4)^c'`. -/
theorem thm_cube_empty_small : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ (K : ℝ) (c' : ℕ), ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdvE n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      (∀ ω : Coins (Gap.par n U).M Q, let pre := (Gap.preW partsT n U Q ω a).val
        ∀ T ∈ Whole.cubeStatesW (Gap.par n U) (Gap.par_one n U) Q pre (Gap.advF U adv) t, Whole.Sizes.stateW ((n + U + 4) ^ c') ⊤ (Gap.par n U) (Gap.par_one n U) Q (pre.1, T)) ∧
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par n U).M Q =>
        let pre := Gap.preW partsT n U Q ω a
        let run := Gap.runW partsT n U Q pre.val adv
        (((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAtE A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ i < t, ((Gap.assignW partsT n U Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ T ∈ Whole.cubeStatesW (Gap.par n U) (Gap.par_one n U) Q pre.val (Gap.advF U adv) t,
          Whole.Sizes.stateW ((n + U + 4) ^ c') (((n + U + 4) ^ c' : ℕ) : ℕ∞) (Gap.par n U) (Gap.par_one n U) Q (pre.val.1, T) := by
  obtain ⟨C, h⟩ := cubeTW_stored_small
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨K, c', h⟩ := h B0 hB
  refine ⟨Gap.constE K C, c', fun n U hn => ?_⟩
  obtain ⟨Q, q1, q2, h⟩ := h (n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hn C q1 q2
  refine ⟨Q, q1, q2, fun A hA a ha adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := Gap.horizon hn hB ht
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ha
  obtain ⟨s1, s2⟩ := h _ (Gap.front_small hA) _ f1 (Gap.cell_zero ha) _ (Gap.advF_ok hadv) t t1
  have e : n + 1 + (U + 1) + 2 = n + U + 4 := by omega
  have p : ∀ ω : Coins (Gap.par n U).M Q, (Gap.preW partsT n U Q ω a).val = (Whole.cubePreW partsT (Gap.par n U) (Gap.par_one n U) Q ω (Gap.frontS U n a).val).val := fun ω => by rw [Gap.preW, val_bind]
  refine ⟨fun ω => ?_, t2.trans (s2.trans (Pr_mono fun ω hω => ?_))⟩
  · have := s1 ω; rw [e] at this
    dsimp only; rw [p]; exact this
  · obtain ⟨⟨g1, g2, g3, -⟩, g4⟩ := hω
    refine ⟨Gap.goodW hn hA ha hadv ⟨g1, g2, g3⟩, ?_⟩
    rw [e] at g4
    rw [p]; exact g4

end RangeLIS.PaperText
