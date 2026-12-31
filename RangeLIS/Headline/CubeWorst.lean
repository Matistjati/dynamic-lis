module

public import RangeLIS.CubeOuter.SlowMain
public import RangeLIS.CubeOuter.SlowFinal

/-!
# Whole-array LIS in `n^(1/3)` times powers of logarithms for every single assignment, final theorem

**Without hypotheses.** As `RangeLIS.Headline.CubeTime`, but the bound holds for **each** assignment, not only for the first `s'` together.
Problem, adversary, random words and parameters are the same; read them there. The theorem is about another program, `cubeSlow`
(`RangeLIS/CubeOuter/SlowFinal.lean`): the same blocks in another chain (`RangeLIS/CubeOuter/SlowDefs.lean`), which spreads the building of
a block over many assignments. It is one explicit program, and the constant in the bound is a number.

**The structure.** Blocks of `M = T²` cells, `T = side (n + 3)`, about `n^(1/3)`. Each block has a copy that answers and a job that makes the next
copy in the background. The job builds a copy from the cells and the tails at the time of an order, then does on it, in order, all events that
have come since. An event in a block pays for about `6 T` budgets of its job, one from an earlier block for two. After `T / 4` events in a block the
new copy takes over and the next one is ordered. No copy ever sees more than `2 (T / 4)` events in its block, and each adds 2 to its age: the age
stays at most `T`.

**The budget** is `2^300 (R + 1)² lg^44 m` steps, where `m = n + M + B + 3` and `lg m = ⌊log₂ (m + 2)⌋ + 1` (`cube_budget`). It is at least the
bound that the proofs give for one unit of work of a block, so no job is ever late. The program has a branch for late jobs all the same: such a job
is thrown away, and a new copy is built at once and paid for. So the answers are right for every other budget too, also for a much smaller one
(`cube_right`); only the bound for the steps needs this one.

**What is proved.** `FineEach` (`RangeLIS/CubeOuter/SlowMain.lean`) says of one run of `s` assignments: **all** `s` lengths are right;
preprocessing, with one step for every random bit, stays below a first bound; and **every one** of the `s` assignments stays below a second bound.
1. Let `C = 2^662 (2a + 8 + e)²`. For all `a` and `e`, every array of `n ≥ 2` cells, every `B`, every policy and every `s ≤ n^a`: with probability
   at least `1 − n^(−e)` the run is fine with `n · C log^46 (n + B)` steps for preprocessing and **`C n^(1/3) log^46 (n + B)` for every single
   assignment**.
2. If all values are at most `n^b` in absolute value: for every `ε > 0` there is a `C` such that the run is fine with `C n^(1 + ε)` and
   **`C n^(1/3 + ε)`**, with the same probability.

The same program also has the property of `CubeTime`, with these bounds (`FineEach.fine` in `SlowMain.lean`). `CubeWorst_coins` is the first half
for an adversary that has coins of its own.

**Where 46 and 2^662 come from.** By the proofs of the parts, one unit of work of a block costs at most `K · 2 (R + 1)² lg^44 m` steps, for one
number `K`. The kernel computes the 44 and checks that `K ≤ 2^299` (`cube_unit_e`, `cube_unit_c`; `K` is about `6 · 10^89`). The budget is this
bound with `2^299` for `K`. An assignment then takes at most `(26 · 2^299 + 344) · 2 (R + 1)² lg^44 m` steps, times `T + n / M + M / T + 1`
(`cube_worst`). The number of repetitions gives the other two logarithms and `(2a + 8 + e)²`. The rest of `C` is about `2^358`: `6^44` because
`lg m` is compared with `lg (n + B)`, `30^46` because `lg` is compared with the natural logarithm, and small factors (`mainConst_le`, `cube_const`
in `SlowMain.lean`). Nobody tried to make these numbers small. In the second half `C` depends on `ε` and `b` too, and is only proved to exist.

**It is about growth only.** For `a = e = 1` and `B = n` the bound for one assignment is below `n log₂ n`, the steps for computing the length anew,
only from about `n = 10^510` on. And for every `n` that occurs the program behaves in another way than for `n → ∞`: one budget is more than a whole
build, so a job is done with its first budget, and no work is spread. The dearest assignment then pays for a whole build, about `n^(2/3)` times
logarithms. At `n = B = 1000` and one repetition (`R = 1`) a budget is `2.5 · 10^138` steps; building a block was measured at about `2 · 10^8`.
Extrapolated from there, a build costs more than one budget, and work begins to be spread, only from about `n = 10^330` on.

**By reading.** What `CubeTime` lists: the cost model (`RangeLIS/CostModel.lean`) and what is not counted. And in addition **`Later`**
(`RangeLIS/Corridor/Later.lean`): a computation can be stopped after any number of steps and resumed, if nobody else writes to what it reads or
has written and nobody reads what it has written before it is finished. It is used at three places of `SlowDefs.lean`:
* `makeS` in `orderS` reads the random words, a tree of cells (`Row`) and a tree of tails. To neither is ever written: a change makes a new path.
  It makes a new copy.
* `itemS` in `roundS` changes this copy. It is the only one to have it: a job is a chain, each piece gets the copy from the piece before it,
  and the copy that answers is another one. It reads trees of tails that the log keeps.
* `flipS` in `roundS` turns a list around.

So a tree of tails must be a tree that is never written to, not one that is changed in place. The old state of a copy is not used again, and nothing
of a job that is thrown away. The budget is computed in preprocessing and counted (`budgetS`); it is a number of `O(1)` words, not of one word
(at least 481 bits at `n = 1000` with the `R` of the theorem). In the cost model freeing memory costs nothing, here as everywhere. A real program frees a copy that is replaced in
parts, during the next period: it has at most a constant number of cells for each step that made it.

**Not in the theorem:** memory. The log of a block that is in time has at most `M + 1` entries, one for each round that is left, but each keeps old
trees of tails; how many nodes are kept alive is not proved. For this program built again in the background after every `2 T²` assignments
`RangeLIS.Headline.CubeSpace` proves a bound, with the same bounds for the time. Also not: more than `n^a` assignments; an adversary that sees the
running time; values without a bound known in advance; a bound for the outcomes of the random words that are not fine.

**What to read to check the claim:** what `CubeTime` lists, and `cubeSlow` (`SlowFinal.lean`), `cubeCosts`, `FineEach` (`SlowMain.lean`), `costs`
(`SlowGood.lean`), `Later`, `SlowDefs.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS

/-- **Final theorem.** -/
theorem CubeWorst :
    (∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 662 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineEach (cubeSlow T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ 46)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46)
            T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineEach (cubeSlow T (T ^ 2) R) (n ^ b) a₀ policy s (C * (n : ℝ) ^ (1 + ε)) (C * (n : ℝ) ^ (1 / 3 + ε)) T words) := by
  exact cubeWorst_of (fun T M R => cubeSlow T M R) rfl le_rfl (fun T R _ => cube_worst T (T ^ 2) R)
    (fun q => 2 ^ 662 * (q : ℝ) ^ 2) fun _ => cube_const

/-- The first half for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the random words, and then
plays `policy g`. The probability is over both. -/
theorem CubeWorst_coins :
    ∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 662 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          FineEach (cubeSlow T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) T z.2 := by
  exact cubeWorst_coins_of (fun T M R => cubeSlow T M R) rfl le_rfl (fun T R _ => cube_worst T (T ^ 2) R)
    (fun q => 2 ^ 662 * (q : ℝ) ^ 2) fun _ => cube_const

end RangeLIS.Headline
