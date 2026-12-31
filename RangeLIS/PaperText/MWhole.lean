import RangeLIS.PaperText.MPartsCube
import RangeLIS.PaperText.MBuild
import RangeLIS.PaperText.NScores

set_option linter.style.longLine false

/-!
# Theorem 1.1 of paper 1 for the program whose components are those of the text

`partsT`: short windows and layers as in `scoresT`, `scoreBuildT` (`NScores.lean`: the legs `legsT` with the search, the strips and the selectors of the text); in them the static scores `staticT`
(`MStaticRead.lean`) and the side ranks from `staticT` with the single source `(0,0)` (`side_ranks_static`). `T₀` is read by the procedure of `lem:static` (`MStaticT0.lean`).

The programs are `Whole.cubePreW partsT`, `Whole.cubeAssignW partsT`, `Whole.cubeRunW partsT`.
-/

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps DynLIS.CubeOuter DynLIS.CubeBlock

namespace Cube

/-- **The parts of the text for the scores.** -/
noncomputable def partsT : Whole.Parts := ⟨partsT_k, partsT_e, scoresT, scoreBuildT⟩

/-- The static scores of the side `legsT` are `staticT`. -/
theorem legsT_use_static : legsT = Layer.sideOpsT ⟨domOps, Static.staticT, K5.selOps mapOps, stripOps domOps, waveOps⟩ (Layer.makeT mapOps) := rfl

end Cube

/-- **Theorem 1.1 of paper 1 for the program of the text**: every single assignment, with its steps. The text: "There is a constant `C` such that for every `B ≥ 1` the following holds, where the constants in `O(·)` depend on `B` only. … The structure
draws `O(log² n)` random bits once, in preprocessing. Consider any initial array, any adversary that chooses every assignment from the lengths reported so far, and any number `t ≤ n^B` of assignments. With probability at least `1-n^{-B}` all of
the following hold. (a) After each of the `t` assignments the structure reports `LIS(A[1..n])`. (b) Preprocessing takes `O(n log^C(n+U))` time. (c) Every single assignment, with its report, takes `O(n^{1/3} log^C(n+U))` time." `B₀` is the
text's `B`, and `K` is the constant in all `O(·)`. In the same event all present copies, trees and tails are right after every assignment (`RepT`).

**The program**: `Whole.cubePreW partsT`, `Whole.cubeAssignW partsT` (an assignment with its report), `Whole.cubeRunW partsT`, for `c = cubePar n U`. The outer half is that of `thm_cube_program`; the short windows, the layers, the static scores and
their builds are those of the text (`partsT`). It is one program for all `n`: the parameters are expressions in `n`, `U`, `Q`.

**Trusted, and not proved.**
* The cost model (`COST_MODEL.md`): a step is a `tick`, a list operation costs the length of the list, a write into an array one step. The arithmetic and the array reads between two ticks are free. That there are only `O(1)` of them has to
  be read off from the definitions.
* `Later`: a computation can be stopped and resumed if nobody else writes to what it reads or has written, and nobody reads what it has written before it is finished. That a job reads only the random numbers, roots of trees whose nodes are never
  changed, a log entry that was taken out before, and its own copy, is by reading. No event of the scores writes into an array.

**Not counted**: the adversary and the list of its reports; the array itself, which is the input; the parameters `S`, `M`, `n'`, `Q`, `⌈log₂(1600M)⌉`, the cap `4SQ+S+2` for the walk, the budget, and the height `rowH c` of the trees of the cells with `2^(rowH c)`;
giving back the memory of a copy that is replaced.

**The budget is not explicit.** `Whole.cubeBudget partsT c Q` is an expression in `Q`, `S`, `M`, logarithms, and the two numbers `partsT_k`, `partsT_e`. These are chosen from an existence theorem (`priceT`). They do not depend on `n`, `U`, `Q`, so this
is one program, but their values are not displayed. The exponent `C` and the constant `K` only exist, too: the numbers of the text (`C = 46`) are those of `Headline.CubeWorst`.

**What is not in this statement.** The size of the stored numbers: `cubeTW_stored_small`, `cubeTW_stored_all` (`MSizeBack.lean`), for an array whose cell 0 is empty or at most `U` in absolute value (it is no position; that the program never reads it is proved for the amortised program, `Whole.Sizes.cell0`, and by reading for this one);
numbers that exist only during an event and the lengths of arrays are not in these theorems. The memory. The unfinished jobs and their logs: that they are right and that no log overflows is in the lemmas (`runW_spec`, `JobInv.room`).
Nothing is claimed for a smaller budget.

**Differences to the text, in the work in the background.** (1) The log is an array of `M+2` cells, used as a ring. On the event of the theorem it never overflows. (2) The balanced search tree with the cells of a block is a tree of fixed shape with
`2^h > M` leaves (`Row`); a change makes a new path. (3) There is a branch for a job that is late: it is thrown away and a copy is built at once. On the event of the theorem it is never taken (`innerW_spec`). The text says that the lengths are right
for every budget; that is about the program of `Headline.CubeWorst`, whose log is a list, and it is not claimed here. (4) The budget, see above. (5) `C`, see above. (6) The order itself begins the build, without paying for it; the text begins it in the
next round. (7) A logged local event keeps one root of the tails and not two, because it does not change the profile before its block. **And the differences in the list at `thm_cube_amortised_text`.** -/
theorem thm_cube_text : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins c.M Q =>
        let pre := Whole.cubePreW partsT c hS Q ω a
        let run := Whole.cubeRunW partsT c hS Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, ((Whole.cubeAssignW partsT c hS Q pre.val.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ i ≤ t, RepT c (rndOf Q pre.val.1) (Whole.cubeScores partsT c hS) (Whole.cubeDict partsT c) (lgY c.Y) (c.trueW A adv i).1.toSkel (run i).val.1.main :=
  Whole.cube_program partsT

/-- **`thm:cube-amortised` for the program of the text.** The text is that of Theorem 1.1 of paper 1, with this in place of (c): "for every `t' ≤ t` the first `t'` assignments, with their reports, take at most `t'·O(n^{1/3} log^C(n+U))` time together."

**The program**: `Whole.cubePre partsT` and `Whole.cubeRun partsT`, for `c = cubePar n U` (`S = max 2 ⌈n^{1/3}⌉`, `M = S²`). The probes, `Local`, `External`, the tails, the trees and the plan of a copy are the programs of `thm_cube_amortised_program`; the short
windows, the layers, the static scores and their builds are `partsT`. Drawing the random numbers is counted: the program reads each of the `Q·⌈log₂(1600M)⌉` fair bits once.

**Trusted, and not proved**: the cost model, as at `thm_cube_text`. **Not counted**: the adversary and its reports, the array itself, and the parameters `S`, `M`, `n'`, `Q`, `⌈log₂(1600M)⌉`, `4SQ+S+2`. There is no budget here. `C` and `K` only exist, and the
size of the stored numbers is in `cubeT_stored_small`, `cubeT_stored_events` and `cubeT_stored_bits` (`MSize.lean`), with the same condition on cell 0 and the same omissions as at `thm_cube_text`. Nothing is said about the memory.

**Differences to the text.** None of them changes a reported length, and the bounds are proved for the program as it is.
* `T₀`: the structure that the text cites for static range-LIS is a program of our own with the bound of `lem:static` (`Corridor.kerBuild`: the numbers `φ(s)`, one product of kernels for each node, a wavelet tree).
* The search (A): `u(t)`, `r₀`, `r₁` come from two sorted arrays of the changed steps and not from the list of the pieces (`NSearch.lean`). The products that give the list of the pieces are computed for short windows only.
* (B) asks also at columns that do not see `p_i`.
* The staircases are stored by the points that define them, and a vertex is found by one binary search. The array of the points of the strips has one more cell than there are strips (`piecesT`).
* Static scores: a reference to a vertex that does not exist is in the text the constant 0, and in the program it leads to some vertex of the list. It is never used for a result.
* Strips: one store with the weights `±1` keeps both `π` and `π₀`; the matrix of the root is made twice; a leaf turns its value round and does not set it.
* Selectors: one array of the pivots is made for all strips of a side.
* (F1): the changed starts are read from the ends of the products and not from the changed `π(ξ)`.
* Outside of the scores: the rows of windows lie in arrays that are written in place, so `externalS` searches before it writes if a point disappears; the cap for the rounds of the walk is a number in the program, `4SQ+S+2`; after a round the walk looks up the layer of
  the pivot (`lookL`); `External` finds `I` itself from the moved tail.

`noncomputable` has three reasons: the constants in the prices, which are no part of the data, `S = ⌈n^{1/3}⌉`, which is a real power, and in `thm_cube_text` the budget. -/
theorem thm_cube_amortised_text : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins c.M Q =>
        let pre := Whole.cubePre partsT c hS Q ω a
        let run := Whole.cubeRun partsT c hS Q pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ t' ≤ t, ((run t').cost : ℝ) ≤ t' * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
          RepT c (rndOf Q pre.val.1) (Whole.cubeScores partsT c hS) (Whole.cubeDict partsT c) (lgY c.Y) (c.true A adv t').1 (run t').val.1 :=
  Whole.cube_amortised_program partsT

end RangeLIS.PaperText
