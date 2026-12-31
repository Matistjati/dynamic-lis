module

public import RangeLIS.CubeSpace.Final

/-!
# Whole-array LIS in `n^(1/3)` times powers of logarithms for every single assignment, in near-linear space, final theorem

**Without hypotheses.** As `RangeLIS.Headline.CubeWorst`, with the same bounds for the time, and in the same event **the memory stays below `n`
times a power of `log (n + B)`**, after every assignment of a run of at most `n^a`. Problem, adversary, random words and parameters are those of
`RangeLIS.Headline.CubeTime`; read them there.

**The structure** (`RangeLIS/CubeSpace/Defs.lean`). `cubeSlow`, the program of `CubeWorst`, may need more and more memory the longer it runs: its
trees share nodes at first, and the sharing may be lost with time. `cubeSpace` runs it for a limited time only. In every period of `2M` assignments,
`M = T²`, about `n^(2/3)`, a new `cubeSlow` is made in the background for the array at the beginning of the period: it is built during the first `M`
assignments, and during the others two logged assignments are replayed on it for each new one. At the end of the period it has seen them all, takes
over, and the old one is dropped. What answers is always a `cubeSlow` that was started fewer than `4M` assignments ago. It is one explicit program,
and the constant in the bounds is a number.

**The budget.** Each of the first `M` assignments of a period pays `(2^302 (R + 1) lg^44 m + 4) (N / M + 2)` steps for the new structure, where
`m = N + M + B + 3`, `N` is the number of cells and `lg m = ⌊log₂ (m + 2)⌋ + 1` (`space_budget`). By `cube_start` this is enough, so the new
structure is never late. For a smaller budget there is another branch: if the new structure is not finished after these `M` assignments, what was
done is thrown away, and it is built at once and paid for. So for **every** budget all answers are right and the memory stays bounded (`space_right`
in `RangeLIS/CubeSpace/Final.lean`); only the bound for a single assignment needs this one.

**What is proved.** `FineSpace` (`RangeLIS/CubeSpace/Memory.lean`) says of one run of `s ≤ n^a` assignments what `FineEach` says, **all** `s`
lengths are right, preprocessing (with one step for every random bit) stays below a first bound and **every one** of the assignments below a second,
and in addition, after every assignment and before the first, that `cubeMemory` stays below a third bound **and counts everything that is stored**
(`Space.Recent`, see below).
1. Let `C = 2^671 (2a + 8 + e)²`. For all `a` and `e`, every array of `n ≥ 2` cells, every `B`, every policy and every `s ≤ n^a`: with probability
   at least `1 − n^(−e)` the run is fine with `n · C log^46 (n + B)` steps for preprocessing, `C n^(1/3) log^46 (n + B)` for every single
   assignment, and **memory `n · C log^46 (n + B)`**;
2. if all values are at most `n^b` in absolute value: for every `ε > 0` there is a `C` such that the run is fine with `C n^(1 + ε)`,
   `C n^(1/3 + ε)` and **memory `C n^(1 + ε)`**, with the same probability.
`CubeSpace_coins` is the first half for an adversary that has coins of its own.

**What `cubeMemory` measures.** The steps of preprocessing, and those of the present period and the two before it, with everything that is done in
the background. **That this is enough is a part of the theorem** (`Space.Recent` in `Memory.lean`): there is a date, fewer than `4M` assignments
ago, such that each field of the state is given by the array of that date and the assignments since. What answers *is* `cubeSlow`, started from
that array and given those assignments; the next one, its two lists and the log are described by equations in the same way; and each cell of the
array for the log is empty or holds one of those assignments. And `cubeMemory` is at least the sum of the steps of preprocessing and of **all**
assignments since that date. So nothing that is older is stored, except what preprocessing made: the random words, two numbers and an array of `2M`
cells. **By reading:** one step makes at most a constant number of memory cells; a job that is not finished holds no more than the steps that were
paid for it have made; and no closure keeps older data alive (the head of `Memory.lean` says why).

One of the three periods is not needed for this. It is for the structure that was replaced last, so a program that frees it in parts during the next
period stays below the bound too. It is the memory between two assignments.

**The size of a cell.** Arithmetic is free in the cost model for numbers of any size. A separate theorem bounds what is stored between two
assignments: if all positions of the policy are in the array, the numbers have `O(log (n + B))` bits, on every tape and after any number of assignments
(`Words.stored_valid` in `RangeLIS/CubeSpace/SizeClosed.lean`; the list of the numbers is `Words.state`). The constant is large for the two budgets,
which are above `2^300`. The condition is needed: an assignment outside the array is logged as it came (`Words.no_bound`). **By reading:** partial
results of a job that is not finished, lengths of lists and arrays, and numbers that exist only during an assignment.

**No new event.** The random words are drawn once and serve for all structures. The event, that the words support all pairs of arrays that occur in
the run, is the one of `CubeWorst`, with as many repetitions: the arrays that a later structure meets are among them
(`RangeLIS/CubeSpace/Ops.lean`).

**Where 46 and 2^671 come from.** As in `CubeWorst`: `log^44` is the bound for a unit of work of a block, and the number of repetitions gives the
other two. Building a `cubeSlow` costs at most `(2^300 + 344) · 2 (R + 1) lg^44 m` steps for each of its `N + M` cells, and the budget has `2^301`
in place of the first factor. An assignment is at most three of `cubeSlow` and a budget (`Space.rateE`), the memory at most `6M` assignments and
preprocessing (`space_const`). In the second half `C` depends on `ε` and `b` too, and is only proved to exist.

**It is about growth only.** The bound for one assignment is below the steps for computing the length anew only from about `n = 10^514` on
(`a = e = 1`, `B = n`). For every `n` that occurs, one budget is more than a whole build, so the first assignment of a period does the whole job, a
build for all `n` cells, more than the dearest assignment of `cubeSlow` (one block); no work is spread (extrapolated: only from about `n = 10^330`
on). There are two structures in memory in place of one. And in the tests, with at most 120 cells, the memory of `cubeSlow` alone did not grow
visibly.

**By reading.** What `CubeWorst` lists: the cost model, and `Later` (`RangeLIS/Corridor/Later.lean`) at the three places of `SlowDefs.lean`. And one
new place:
* `renewS` in `startS` and `stepS` makes the next structure. It reads the random words and two lists, the array for which the structure before was
  made and the assignments since. Nobody writes to them. Its own array and the new structure are given to nobody before it is finished; if it is
  late, they are given to nobody at all, and another run of `renewS` reads the same two lists. The current array of the structure that answers is
  not read, so nothing has to be copied at the moment of the order. The log of the present period is also kept in an array of `2M` cells, which only
  the assignments write and read, not a job.

**Not in the theorem:** more than `n^a` assignments; an adversary that sees the running time or the memory; values without a bound known in advance;
a bound for the outcomes of the random words that are not fine; the memory of `cubeSlow` alone.

**What to read to check the claim:** what `CubeWorst` lists, and `RangeLIS/CubeSpace/Defs.lean`, `cubeSpace` (`Final.lean`), `Stored`, `Recent`,
`cubeMemory` and `FineSpace` (`Memory.lean`), and for these `after` (`Ops.lean`) and `reached`. (What the ledger in `cubeMemory` adds up need not be
read: the theorem has a bound for it from both sides.)
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS

/-- **Final theorem.** -/
theorem CubeSpace :
    (∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 671 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineSpace (cubeSlow T (T ^ 2) R) (cubeSpace T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) (n * (C * Real.log (n + B) ^ 46)) T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineSpace (cubeSlow T (T ^ 2) R) (cubeSpace T (T ^ 2) R) (n ^ b) a₀ policy s (C * (n : ℝ) ^ (1 + ε))
            (C * (n : ℝ) ^ (1 / 3 + ε)) (C * (n : ℝ) ^ (1 + ε)) T words) := by
  exact cubeSpace_of (fun T M R => cubeSlow T M R) (P := ⟨26 * 2 ^ 299 + 344, 44⟩) (Q := startPrice) rfl le_rfl (show 1 ≤ 44 by norm_num) le_rfl
    (fun T R _ => cube_worst T (T ^ 2) R) (fun T R _ => cube_start T (T ^ 2) R) (fun q => 2 ^ 671 * (q : ℝ) ^ 2) fun _ => space_const

/-- The first half for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the random words, and then
plays `policy g`. The probability is over both. -/
theorem CubeSpace_coins :
    ∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 671 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          FineSpace (cubeSlow T (T ^ 2) R) (cubeSpace T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) (n * (C * Real.log (n + B) ^ 46)) T z.2 := by
  exact cubeSpace_coins_of (fun T M R => cubeSlow T M R) (P := ⟨26 * 2 ^ 299 + 344, 44⟩) (Q := startPrice) rfl le_rfl (show 1 ≤ 44 by norm_num) le_rfl
    (fun T R _ => cube_worst T (T ^ 2) R) (fun T R _ => cube_start T (T ^ 2) R) (fun q => 2 ^ 671 * (q : ℝ) ^ 2) fun _ => space_const

end RangeLIS.Headline
