import RangeLIS.PaperText.SingleLine
import RangeLIS.PaperText.SingleSpace
import RangeLIS.PaperText.SweepText

/-!
# cor:single on one page, for programs that compute their parameters

**Paper 1, cor:single**: "In cor:indel the bounds for insertions and deletions also hold for *every single* one of them."  Statements only, as in `UniformThe.lean`; the proofs are in the files that are named.

| text | here | given to the program, besides the input and the random bits | proof |
|---|---|---|---|
| cor:single, ranges | `single_line` | `n₀`, `r` (from ε), `p ≤ r` (from ε, a) | `SingleLine.lean` |
| cor:single, whole array, times of thm:cube | `single_cube` | `k`, `e` (fixed), `q` (from `B₀`) | `SingleCube.lean` |
| cor:single, whole array, thm:space | `single_space` | `q` (from `a`, `e`) | `SingleSpace.lean` |

The array of a list is the one of lem:sweeps (`Sweep.lem_sweeps`): one operation makes at most one assignment for each position.
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText.The

section
open Steps Gap XGap Sweep
open RangeLIS.PaperText.B (lineT)

/-- **cor:single, ranges**: every single operation, insertions and deletions included, takes `O((n+1)^(1-a+ε))` time; `LineBounds`: right answers, queries `O((n+1)^(a+ε))`, preprocessing and space `O((n+1)^(1+ε))`; deterministic. -/
theorem single_line : ∀ ε : ℝ, 0 < ε → ∃ (n₀ r : ℕ) (K : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r, ∀ n : ℕ, 1 ≤ n → let V := sweepV (worP (lineT n₀ p r)) n
    ∀ xs : XGap.Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
      LineBounds V (memS (memP (lineT n₀ p r)) n) K ε a n xs run ∧
      ∀ x ∈ run, ∀ e, x.op = .edit e → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε) :=
  cor_single_uniform

end

section
open RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform Sweep.Uniform
open DynLIS.CubeOuter (lg)

/-- **cor:single, whole array, with the times of thm:cube**: every single operation takes `K n^{1/3} log^C(n+U)` steps, with its report. -/
theorem single_cube : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ n U : ℕ, 2 ≤ n → ((q * lg (Sweep.sizeW n + 1) * bits (Gap.par (Sweep.sizeW n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ m : ℕ, q * lg (Sweep.sizeW n + 1) * bits (Gap.par (Sweep.sizeW n) U).M ≤ m →
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := startR κ q U n (GrowList.stream ω) xs
        let assign := stepR pre.val.1
        let reports := (Sweep.Whole.runR U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ i < t, (Sweep.Whole.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C :=
  thm_cube_single_uniform

/-- **cor:single, whole array, with thm:space**: the same with exponent 53, and at most `K n log^53(n+U)` words, also inside an operation. `SpaceSays` (`SingleSpace.lean`) spells it out. -/
theorem single_space (a e : ℕ) : ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, 2 ≤ n → let k := (spaceT q n).val
    SpaceSays a e K n U (spaceT q n).cost (spaceK k) (tapeK k) :=
  thm_space_single_uniform a e

end

end RangeLIS.PaperText.The

#print axioms RangeLIS.PaperText.The.single_line
#print axioms RangeLIS.PaperText.The.single_cube
#print axioms RangeLIS.PaperText.The.single_space
#print axioms RangeLIS.PaperText.Sweep.lem_sweeps
#print axioms RangeLIS.PaperText.Sweep.editT_nodup
#print axioms RangeLIS.PaperText.Sweep.cor_single
#print axioms RangeLIS.PaperText.thm_cube_single
#print axioms RangeLIS.PaperText.thm_space_single
