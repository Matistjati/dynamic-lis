module

public import RangeLIS.CubeOuter.MainPaper
public import RangeLIS.CubeOuter.Final

/-!
# Whole-array LIS in `n^(1/3)` times powers of logarithms for each assignment, final theorem: correctness and running time

**Without hypotheses.** The theorem is about one program, `cubeOps` (`RangeLIS/CubeOuter/Algorithm.lean`), which returns its steps with its values.
`cube_good` (`RangeLIS/CubeOuter/Final.lean`) proves that it satisfies the contract `ChainGood` of `RangeLIS/CubeOuter/Blocks.lean`: on every table
of ranks that supports the true history of the array, all answers are right and the steps are bounded. `cubeTime_of`
(`RangeLIS/CubeOuter/MainPaper.lean`) goes from there to the theorem.

**The problem.** An array of `n ≥ 2` cells, numbered from 0, each an integer or empty. An assignment `A[x] := y` changes one cell (`x ≥ n` has no
effect; there is no operation that empties a cell). After every assignment the length of a longest strictly increasing subsequence of the whole
array is reported: `lis` in `DynLIS/Spec.lean`, by brute force.

**The structure.** `start` gets the array, random words and a number `B` that bounds all values, those of the array and those that will ever be
assigned; `step` gets one assignment and returns the new state and a length. Both return their steps. The algorithm uses blocks of `M = T²` cells,
`T = side (n + 3)`, which is about `n^(1/3)`. The variant finds the place of a local change by a walk over the pivots and not from a witness path,
keeps no private labels and no second copy of a block, and one table of random words serves all blocks. Three choices are listed in
`RangeLIS/CubeOuter/ChainDefs.lean`; in addition a layer of pivots that is larger than the average (`c = 1`) is dropped. Fixed in advance are `n`,
`B`, and the exponents `a` and `e`; the number of random words depends on `a` and `e`.

**The adversary.** `policy` maps the lengths reported so far, latest first, to the next assignment. It is any function, chosen when the array,
`B`, all parameters and the algorithm are known, but before the random words are drawn. It sees neither the words nor the steps. All values it can
return are between `−B` and `B`. `CubeTime_coins` is the same for an adversary that has coins of its own, independent of the words.

**The random words.** `R` words of `w` bits, uniform and independent, are drawn once, before the run: `w R = O(log² n)` bits. The structure reads
them as a table of ranks (`DynLIS.Headline.ranks`: the low bits of a word, plus one). `prob` is the fraction of the `2^(w R)` outcomes.

**What is proved.** `Fine` (`RangeLIS/CubeOuter/MainRun.lean`) says of one run of `s` assignments: **all** `s` lengths are right; preprocessing,
with one step for every random bit, stays below a first bound; and for **every** `s' ≤ s` the first `s'` assignments take together at most `s'`
times a second bound. So the bound for the assignments is amortised, from the first one on, without an extra term for the preprocessing.
1. For all `a` and `e` there is a constant `C`, such that for every array of `n ≥ 2` cells, every `B`, every policy and every
   `s ≤ n^a`: with probability at least `1 − n^(−e)` the run is fine with `n · C log^46 (n + B)` steps for preprocessing and
   **`C n^(1/3) log^46 (n + B)` for each assignment**. `C` does not depend on the array, `B`, the policy or `s`.
2. If all values are at most `n^b` in absolute value: for every `ε > 0` there is a `K` such that the run is fine with `K n^(1 + ε)` and
   **`K n^(1/3 + ε)`**, with the same probability.

Correctness and time hold together, in one event. On the other outcomes nothing is said, also not about the time, so this is not a bound on the
expected time.

**By reading.** The steps are those of the shared cost model (`RangeLIS/CostModel.lean`); they bound the time on a word RAM up to a constant if numbers have
`O(1)` words, so if `B` and the positions are at most a power of `n`. Not counted: computing `n`, `T`, `R`, `w` and the limit for the walk of a local search
(`O6.fuelOf`), numbers that depend on `n`, `a` and `e` only and are needed once, in `O(n)`. The state contains two functions: a strip of a block
(`DynLIS.CubeBlock.K6.Strip`) keeps how the cuts at its two sides are read. They are made when the strip is built, from arrays and numbers only, are copied and
never wrapped, and every call of them is paid. Making the table of ranks takes a constant number of operations for each of its `(⌊log₂ M⌋ + 1) R ≤ w R` entries,
which the steps for the random bits cover; reading an entry is free, as for an array.

**What the bound means.** It is about growth, and the constants are very large. The power 46 is that of the contract, 44, plus 2. The kernel
computes the 44 from the proofs of the parts (`cube_good_e` in `RangeLIS/CubeOuter/Final.lean`); nobody tried to make it small. `C` and `K` are not
computed. Measured for `n = 1000`, `a = e = 1`: about `2 · 10^11` steps for one assignment, where computing the length from the
array takes about `10^4`. By extrapolation the program is not faster than that for any `n` below about `10^14`. The sampled pivots matter only in
blocks with more than `800 T` cells, so for `n` above about `5 · 10^8`; below that the short windows give every answer.

**Not in the theorem:** a bound for one single assignment (some of them build a block anew; `CubeWorst` has such a bound, with the same power of
the logarithm, for another program); memory; more than `n^a` assignments; an adversary that sees the running time; values without a bound known
in advance.

**What to read to check the claim:** the program `cubeOps` (`RangeLIS/CubeOuter/Algorithm.lean`), because the conclusion alone also holds for brute
force that claims to cost 0 (`brute_good` in `Tests/CubeTime.lean`); `DynLIS/Spec.lean`; `SomeWrong`, `played` and `ranks`
(`DynLIS/Cube/Model.lean`); `prob` (`RangeLIS/Headline/Model.lean`); `cubePrep`, `cubeRun`, `Fine`; `ChainOps`, `play` and `side`
(`RangeLIS/CubeOuter/Blocks.lean`). That the steps which `cubeOps` returns are those of its work is checked by `Checks/Charges.lean`, with sorting
(`msort`) and the product of two kernels (`ant`) by their own counts (`RangeLIS/Charges/Static.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS

/-- **Final theorem.** -/
theorem CubeTime :
    (∀ a e : ℕ, ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          Fine (cubeOps T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ 46)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          Fine (cubeOps T (T ^ 2) R) (n ^ b) a₀ policy s (K * (n : ℝ) ^ (1 + ε)) (K * (n : ℝ) ^ (1 / 3 + ε)) T words) := by
  exact cubeTime_of (fun T M R => cubeOps T M R) (P := cube_good.1) (congrArg (· + 2) cube_good_e) le_rfl fun T R _ => cube_good.2 T (T ^ 2) R

/-- The first half of the final theorem for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the
random words, and then plays `policy g`. The probability is over both. -/
theorem CubeTime_coins :
    ∀ a e : ℕ, ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          Fine (cubeOps T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) T z.2 := by
  exact cubeTime_coins_of (fun T M R => cubeOps T M R) (P := cube_good.1) (congrArg (· + 2) cube_good_e) le_rfl fun T R _ => cube_good.2 T (T ^ 2) R

end RangeLIS.Headline
