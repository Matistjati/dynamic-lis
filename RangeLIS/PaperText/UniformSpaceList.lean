import RangeLIS.PaperText.UniformGrowSpace

/-!
# `cor:indel` (b) for `thm:space`, for one program that computes its numbers

| text | Lean |
|---|---|
| `cor:indel` (b): lists of at most `n` places, with the bounds of `thm:space` | `thm_space_list_uniform` |

The program is the structure `spaceFamU` of `UniformGrowSpace.lean` for one length `n`. Its proof is `space_fineU` there.
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform Cube.GrowList
open RangeLIS.PaperText.XGap (Edit)

/-- **`thm:space` for lists with insertions and deletions, for one program that computes its numbers.** The statement is that of `thm_space_list` (what it says is written there), for `start` and `step` of `spaceFamU U q`. **The program gets** `n`, `U`, the list, the random bits (any `m ≥ need n` of them, and `need n ≤ K log² n`), and one natural
number `q`, which depends on `a` and `e` only. `pre.val.1.1` are its numbers and `pre.val.1.2` the random words.

The memory is written with `MemAt` (between two operations) and `MemIn` (after each assignment inside an operation), which say the same as `mem` in `thm_space_list`: `cubeMemory`, the new array, the layout, and what the operation writes. The stored numbers (`cells`) are taken off the bound, so with them the memory is at most `K n log^48(n+U)`.
The last clause says that all stored numbers are small. -/
theorem thm_space_list_uniform (a e : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → let q := 2 * (a + 1) + 8 + (a + e + 1); let F := spaceFamU U q
    (F.need n : ℝ) ≤ K * Real.log n ^ 2 ∧ ∀ m : ℕ, F.need n ≤ m →
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t ≤ n ^ a,
      1 - 1 / (n : ℝ) ^ e ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := F.start n (fun i => stream ω i) xs
        let B := F.step n pre.val.1
        let reports := (GapList.runS U B pre.val.2 adv t).val.2
        let state := fun i => (GapList.runS U B pre.val.2 adv i).val.1
        let room := K * n * Real.log (n + U) ^ 48 - pre.val.1.1.1.cells
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ 48 ∧
        (∀ i < t, GapList.isSet (GapList.ed U B pre.val.2 adv i) → (GapList.ct U B pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 48) ∧
        (∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U B pre.val.2 adv t', GapList.ct U B pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U B pre.val.2 adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 48)) ∧
        (∀ i ≤ t, MemAt U q n pre.val.1.2 (state i) room) ∧
        (∀ i < t, MemIn U q n pre.val.1.2 (state i) (GapList.ed U B pre.val.2 adv i) 0 room) ∧
        ∀ i ≤ t, GapList.GapNums (max (12 * n) (U + 1)) (state i).1 ∧ GapSpace.Sized (slotN n + 1) (U + 1) q (state i).2 := by
  obtain ⟨K, hK, h⟩ := space_fineU a e
  refine ⟨K, hK, fun n U hn => ?_⟩
  intro q F
  obtain ⟨h1, h2⟩ := h n U hn
  refine ⟨h1, fun m hm xs hx hU adv hadv t ht => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have pr : 1 - 1 / (n : ℝ) ^ e ≤ 1 - 1 / (n : ℝ) ^ (a + e + 1) :=
    sub_le_sub_left (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ n1 (by omega))) 1
  refine pr.trans ((Pr_row hm (h2 xs hx hU adv hadv t ht)).trans (Pr_mono fun ω w => ?_))
  have c := congrArg SpaceNums.cells (F.start n (fun i => stream ω i) xs).val.1.1.2
  dsimp only
  rw [c]
  refine ⟨w.rep, w.start, w.set, w.sum, fun i hi => (w.st i hi).1, fun i hi => ?_, fun i hi => (w.st i hi).2⟩
  have z := w.op i hi 0
  rw [Nat.cast_zero, add_zero] at z
  exact z

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_space_list_uniform
