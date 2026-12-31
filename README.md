# Dynamic longest increasing subsequence, exact, under point assignments: Lean proofs

Lean 4 proofs for two papers by Joshua Andersson (2026):

* **Paper 1**: *Exact Longest Increasing Subsequence under Point Assignments in Õ(n^(1/3)) Time, and a Lower Bound* (https://hexagonmath.org/2612.12846)
* **Paper 2**: *Exact Range Longest Increasing Subsequence Queries under Point Assignments: Conditionally Optimal Exponents* (https://hexagonmath.org/2612.12870)

The dynamic **longest increasing subsequence** (LIS) problem: an array of `n` integers changes by assignments `A[x] := y`, and wanted is the exact length of a longest strictly increasing subsequence, of the whole array after every assignment (paper 1) or of any
subarray `A[l..r]` (*ranges*; a deterministic structure in paper 1, faster randomised ones in paper 2). In Lean this length is defined by brute force over all subsequences.

**Who made this.** The algorithms, the proofs and this formalisation were produced by AI systems, directed by the author: Anthropic's Claude, and for paper 2 also OpenAI's Codex.
Most of the lower bound for the whole array (`RangeLIS/LowerWhole/`) was written by another AI system, OpenAI's Codex. 
**No human has checked them yet.** The reviews of the statements and proofs were made by AI systems, too.
Lean checks the proofs. It does not check that the statements say what they should: see "What to read and what to trust".

## From the papers to Lean

Names are in the namespace `RangeLIS`. "Steps" are counted by the programs themselves (`COST_MODEL.md`); "word RAM" means instructions of a machine that is defined in Lean.

### Paper 1: the whole array, and ranges without random bits

| Paper 1 | Lean | File | What it states |
|---|---|---|---|
| Theorem 1.1 | `Headline.CubeWorst` | `RangeLIS/Headline/CubeWorst.lean` | whole array, randomised: with high probability all lengths are right and every assignment takes `Õ(n^(1/3))` steps |
| Theorem 9.1 | `Headline.CubeTime` | `RangeLIS/Headline/CubeTime.lean` | the amortised version |
| Theorem 10.2 | `Headline.CubeSpace` | `RangeLIS/Headline/CubeSpace.lean` | the version with `Õ(n)` space |
| Theorem 10.2 | `Ram.wholeLIS` | `Challenge.lean`, `Solution.lean` | one program of a word RAM: with high probability all lengths are right, every single assignment takes `n^(1/3)` instructions, preprocessing `n`, and the memory has `n` cells, up to logarithms |
| Theorem 1.4 | `Headline.Corridor` | `RangeLIS/Headline/Corridor.lean` | ranges, deterministic: right answers; steps of a query and, amortised, of an assignment; space |
| Theorem 1.5, Theorem 1.3 | `Headline.CorridorWorst` | `RangeLIS/Headline/CorridorWorst.lean` | the same with a bound for every single assignment; `n^(1-a+o(1))` and `n^(a+o(1))` steps |
| Theorem 1.3 | `Ram.intervalLIS` | `Challenge.lean`, `Solution.lean` | one program of a word RAM such that for every `k`, every `α` in `[0, 1]` and `ε > 0`, and at most `n^k` operations, every single assignment takes `n^(1-α+ε)` instructions and every single query `n^(α+ε)`, after preprocessing in `n^(1+ε)` instructions and with as many memory cells, all times `C · log(n + B)`; `B` bounds the integers |
| Theorem 18.3 | `Corridor.corridor_good` | `RangeLIS/Corridor/Good.lean` | the structure for one snapshot of the array |
| Theorem 11.1 | `Headline.WholeLower_reduction`, `WholeLower` | `RangeLIS/Headline/WholeLower.lean` | whole-array parity after each assignment, randomised. Under the OMv assumption below, `a ≥ 1/5` for expected total declared cost at most `P(N) + ct N^(a+η(N))`, `η(N) → 0` |
| the same, deterministic | `Headline.WholeLowerDet_reduction`, `WholeLowerDet` | same file | |
| Remark 11.4 for exact lengths | `Headline.WholeLowerPaid_reduction`, `WholeLowerPaid`, `WholeLowerPaidRand…` | same file | silent assignments (exponent `a`) and paid requests for the exact length (exponent `b`). Under the OMv assumption below, `a ≥ 1/5` or `2a + b ≥ 1` |
| Remark 11.4 | `Headline.WholeLowerPaidParity_reduction`, `WholeLowerPaidParity` | `RangeLIS/Headline/WholeLowerMore.lean` | the same if only the parity of the length is reported |
| Remark 11.3 | `Headline.WholeLowerThreshold_reduction`, `WholeLowerThreshold` | same file | under the same OMv assumption, `a ≥ 1/5` for reporting `[LIS ≥ K]` after each assignment. Require uniform guarantees for every `K ∈ {1, …, N}` given at setup, only when `LIS ∈ {K−1, K}` initially and after each assignment |
| Theorem 11.1, Remark 11.4, Remark 11.3 | `Headline.WholeLowerTapes…`, `WholeLowerPaidParityTapes…`, `WholeLowerThresholdTapes…` | same file | the same three for structures that draw fair random bits while they work, without a bound on their number |
| lower bounds for ranges of an earlier paper | `Headline.L1_reduction`, `L1`, `L2_reduction`, `L2` | `RangeLIS/Headline/L1.lean`, `L2.lean` | `2a + b ≥ 1` and `a + 2b ≥ 1` under OMv, with polynomial preprocessing and `AmortBound` for assignments (`a`) and range queries (`b`) in the deterministic model |

| Theorem 1.1, Theorem 9.1, Theorem 10.2, Theorem 1.3 | `PaperText.The.cube`, `The.cube_amortised`, `The.space`, `The.line`, `The.line_half` | `RangeLIS/PaperText/UniformThe.lean` | the same results **for programs that compute their parameters with counted steps**, each statement in full on one page; these programs follow the text |
| Corollary 20.4 | `PaperText.The.indel`, `The.cube_list`, `The.space_list` | `RangeLIS/PaperText/UniformThe.lean` | insertions and deletions, amortised |
| Corollary 20.6 | `PaperText.The.single_line`, `The.single_cube`, `The.single_space` | `RangeLIS/PaperText/SingleThe.lean` | the same bounds for every single insertion and deletion |
| Corollary 20.7 | `PaperText.The.grow_ranges`, `The.grow_cube`, `The.grow_space` | `RangeLIS/PaperText/UniformThe.lean` | lists whose length changes without a limit |
| Corollary 20.2 | `PaperText.thm_cube_empty`, `thm_cube_amortised_empty`, `thm_space_empty` | `RangeLIS/PaperText/YGap.lean` | assignments that empty a position |

`CubeTime_coins`, `CubeWorst_coins` and `CubeSpace_coins` are the same theorems for an adversary that uses random bits of its own.
The theorems named `…_reduction` assume no OMv hardness. A violation of the exponent bound gives an online OMv algorithm with total declared cost
`O(n^(3-ε))` for some fixed `ε > 0`, including preprocessing, on every input and seed. All products are right together with probability at least `2/3` on each input (always in the deterministic case).
The theorems without `_reduction` deduce the bounds under the class assumptions below (`ROMvConj`, `OMvConj`). The two reductions for Theorem 11.1 allow any `U` of rate `0 ≤ a < 1/5` in `P(N) + t U(N)`.

For the whole-array lower bounds one structure serves all `N ≥ 1`, with initial and assigned values in `{1, …, 2N}`. For each initial array and finite legal stream fixed before the coins,
the error is at most `1/3` per answer (zero for deterministic structures). The expected total includes all reports and polynomial setup `P(N)` once, even on runs with errors.
Here `t ≥ 0` counts assignments, `c` is fixed and the exponents are nonnegative. At setup the finite-seed structures get a bound `h` on both `N` and the stream length and a uniform seed.
The guarantees hold for every such `h`. The `Tapes` structures receive no horizon.

### Paper 2: ranges with random bits, the whole curve

| Paper 2 | Lean | File | What it states |
|---|---|---|---|
| Theorem 1.1 | `Short.the_plain_uniform` | `RangeLIS/Short/ShortUniformThe.lean` | **read this first**: the answers and the time of Theorem 1.1, written out in elementary words |
| Theorem 1.1 | `Short.the_curve_uniform` | `RangeLIS/Short/ShortUniformThe.lean` | the whole theorem: with high probability all answers are right; `n^(1+ε)` steps for preprocessing, `t n^α` for the first `t` assignments together, for every `t`, and `n^(β+ε)` for every query, `β = max {1-2α, (1-α)/2}`; space; random bits; one program for all `n` |
| Corollary 1.2 | `Short.the_third_uniform` | `RangeLIS/Short/ShortUniformThe.lean` | `α = 1/3`: `n^(1/3+ε)` steps for every query, `t n^(1/3)` for the first `t` assignments together |
| Theorem 1.3 | `Short.one_level` | `RangeLIS/Short/ShortMore.lean` | the simpler structure with one level, with the program `tradeText` |
| Theorem 16.3 | `Short.the_below_uniform` | `RangeLIS/Short/ShortUniformThe.lean` | the structure of the paper, for a given `S`, with the program `thePieces` |
| Theorem 16.4 | `Short.the_above_uniform` | `RangeLIS/Short/ShortUniformThe.lean` | above `1/3` only powers of the logarithm are lost |
| Corollary 17.2 | `Short.the_lists_uniform`, `Short.the_third_lists_uniform`, `Short.the_above_lists_uniform`; `list_trade` | `RangeLIS/Short/ShortUniformThe.lean`; `RangeLIS/PaperText/XGapTradeMain.lean` | the same with insertions and deletions; `list_trade` is for Theorem 1.3 |
| Corollary 17.3 | `Short.the_grow_uniform` | `RangeLIS/Short/ShortUniformThe.lean` | lists whose length changes without a limit; random bits that no build has read yet are not counted as space |
| Section 18 | `Short.the_cells_uniform` | `RangeLIS/Short/ShortUniformThe.lean` | arrays with empty positions |
| Section 18 | `Short.the_sized_uniform` | `RangeLIS/Short/ShortSizeFinal.lean` | the size of the stored numbers, only in part: see below |
| Section 18 | `Curve.curve_text` | `RangeLIS/Curve/WECurve.lean` | a second, independent-in-part proof of Theorem 1.1, by a longer algorithm |

`RangeLIS/Short/SHORT.md` goes on from here: every numbered statement of paper 2 with its Lean theorems and files, and how they differ from the text.

**What these theorems do not say.** They are about steps that the programs count themselves. A program that computes every answer by brute force and does not count this work satisfies the same bounds: `cheat_curve_uniform` in `Tests/Short/UniCheat.lean` proves this. So the theorems say something about time only together
with the text of the program, and that it counts honestly was checked by reading and by a checker that is a program too (`scripts/check_short.sh charges`).

**The second proof** is in `RangeLIS/Curve/`, with `CURVE.md` as its table of contents. It was finished first and follows a longer text that is not published. It shares Theorem 1.3, the limits and most of the sections 3 to 10 of paper 2 with the first proof, but not the sections 11 to 15; and `RangeLIS/Short/` imports many of its files.

**The lemmas of paper 1.** `RangeLIS/PaperText/` has Lean theorems for its numbered lemmas except those on the lower bound, **as the text states them**, and those of the first sections of paper 2 that both papers use. `RangeLIS/PaperText/LABELS.md` lists them
by number, and `RangeLIS/PaperText/README.md` says what is not proved there.

**An earlier result** is here, too: `Headline.BelowHalf` (`RangeLIS/Headline/BelowHalf.lean`) and, for a word RAM, `Ram.belowHalfLIS` (`ChallengeBelow.lean`), ranges with both operations in `n^(4/9)` up to logarithms, amortised for
assignments. It is not a theorem of the two papers, and paper 2 has the better exponent. But it is the only one of the randomised results for ranges with a theorem about a machine. Files of `RangeLIS/Short/` and `RangeLIS/Curve/` use its parts.

## What to read first

1. **Paper 2: `Short.the_plain_uniform`** in `RangeLIS/Short/ShortUniformThe.lean`, with the definitions that it uses (`PlainUniform` in `RangeLIS/Short/ShortUniformMore.lean`), then the other theorems at the end of `STATEMENTS.md`, and `RangeLIS/Short/SHORT.md`. `Checks/Short/short.ref` has the statements and axioms of all theorems of the table above and of the lemmas, and the definitions behind them.
2. **Paper 1: `Challenge.lean`.** It is the shortest complete statement. It imports only Mathlib and defines everything else that it uses: the problem, a word RAM, its input and output. There is no cost model in it, and
   nothing about the algorithms. `Solution.lean` has the proofs, and `lake comparator` checks that both state the same. `ChallengeBelow.lean` does the same for the earlier result.
3. **The theorems of paper 1 with counted steps**: `RangeLIS/PaperText/UniformThe.lean` and `SingleThe.lean`, two pages with statements in full; those of `RangeLIS/Headline/` in `STATEMENTS.md`, with the definitions that say what is claimed, and the comment at the top of each file in `RangeLIS/Headline/`.
4. **What a step is**: `COST_MODEL.md`.

## What is not proved, or only by reading

"By reading" means that AI systems have read the program or the proof for this, and nobody else.

**There is no machine in the theorems that count steps**, and those of paper 2 are all of this kind. A program that does work without counting it could satisfy the same bounds, so a reader has to check that the steps are counted honestly.

### Paper 2

| Claim of Theorem 1.1 and Theorem 16.4 | Lean |
|---|---|
| With probability at least `1-n^(-B)` all answers to `t ≤ n^B` operations are right, for each adversary that is a function of the earlier answers; all `n ≥ 2` | in the theorem |
| The same if the adversary also draws random bits of its own | average over these bits; not formal |
| Time of the preprocessing, of every query and of the assignments of every prefix, for every outcome of the random bits | in the theorem, in steps |
| Space at every moment, for every outcome | in the theorem, as a sum of array cells and steps |
| There are `polylog n` random bits | in the theorem |
| They are drawn once; the values are only compared and copied | by reading |
| A step is a constant number of operations of a word RAM | by reading |
| All other stored numbers have `O(log n)` bits | only in part, for Theorem 1.1: `the_sized_uniform` |

* **What a reader has to check** in the program: that a step pays for a constant number of operations, that arrays are changed in place and never read in a state from before such a change, that stored functions use only values that a machine can keep, and that numbers stay small.
* **Numbers.** Arithmetic costs one step for numbers of any size. `the_sized_uniform` says nothing for `n` below a constant. The numbers computed at the start are at most `(n+2)^e` with a constant `e`. For `α > 1/2` this holds for all numbers of the structure. For `α ≤ 1/2` those in the file and in the outer frame are at most `(n+t+2)^e` after
  `t` operations, for all `t` and all random bits; those in the groups of all levels for `t ≤ n^B`, with probability at least `1-n^(-B)`. **Not covered**: the values of the array, stored functions, numbers that exist only during one operation, the lists of changed rectangles and the old versions inside a leaf unit, in a low
  calculation what it keeps of the terms besides their rectangles, and the numbers of the items. For Theorem 16.3, Theorem 16.4 by themselves and for lists there is no such theorem. Dates count from the start, so they have `O(log n)` bits for `t ≤ n^B`, but not for every `t`.
* **Constants and parameters.** Lean proves only that good constants exist: ten natural numbers that depend on `α`, `ε` and `B`, but not on `n`. One program, `theCurve`, works for all `n`; it computes its parameters from `n`, and these steps are counted. In Theorem 16.3, Theorem 16.4 and Theorem 1.3 `S` is an input. The logarithm of
  a number that is polynomial in `n`, and a power of two of this size, count as one step. For `n` below a constant every answer is computed from scratch.
* **Stopping.** Of the tests in Subsection 16.3 of the paper the program has only the limits of the steps.
* **Lists.** An empty place is a given integer below all values. The text has a symbol `⊥`.
* **Single lemmas.** Some Lean theorems say less than the lemma in the text: Theorem 13.1, Lemma 12.4, Lemma 12.5 and Lemma 12.6 are for helpers with common rates, Lemma 13.2 has the sums of Theorem 13.1 as a hypothesis that no Lean theorem supplies, and Lemma 13.3, Lemma 6.1, Lemma 6.2, Lemma 8.1,
  Lemma 5.5, Lemma 14.4, Lemma 15.1, Lemma 15.2, Lemma 16.2 and Lemma 15.5 differ in other ways. The table in `SHORT.md` has all of it. The proofs of the final theorems are complete without them.
* **Tests** were made only on tiny inputs, and most parts of the program were run alone. With small numbers in place of the constants of the proof, and so with very few random layers, the program for the groups also gave wrong answers. In all these cases every layer missed the pair, which the theorem does not exclude. The
  tests say nothing about large `n`.
* **The second proof** (`Curve.curve_text`) has weaker bounds in two places: the first `t` assignments take `n^(1+ε) + t n^α`, and its theorem above `1/3` is for `t ≥ n/S` only as strong as Theorem 16.4 (`Curve.curve_above`, `Curve.Above.above_late`). It is given its rounded powers of `n`, and the time to compute these is not counted.
  Its theorem on the size of numbers is `Curve.Size.curve_sized`. `CURVE.md` says more.

### Paper 1

* **The theorems about a word RAM** (`Ram.intervalLIS`, `Ram.wholeLIS`) need no cost model, but they are about growth and nothing else. The bound for an assignment in `Ram.wholeLIS` is below `n` only from about `n = 2^2300` on. The words have `O(log(n + B))`
  bits, but with a factor of at least 1000. In `Ram.wholeLIS` nothing is claimed for the random words outside of the stated probability, also not that the program stops. The program of `Ram.intervalLIS` was run in a simulator, on arrays with at most 9
  positions; that of `Ram.wholeLIS` cannot be run to the end, because its preprocessing is too long. The other results of the paper have no such theorem. `RangeLIS/Machine/README.md` has the exact numbers. For the earlier result the numbers are larger still:
  `n = 2^12677` and a factor of 12,200, and its program was run only for `n ≤ 3`.
* **Text and formal proof.** For ranges the formal algorithm is that of the text, up to small differences. For the whole array it is a *variant*: it has the same parts, but some parameters and some procedures inside them are different. Appendix D of the
  paper lists the differences. The lemmas and programs that follow the text are proved separately in `RangeLIS/PaperText/`; there Lemma 6.2, Lemma 5.3 and Theorem 4.2 contain neither times nor counts. The counts are separate theorems
  (`Cube.probe_count`, `Cube.loc_counts`, `Cube.ext_counts`, and `thm_cube_counts` for their totals), and the steps of their
  procedures are part of `thm_cube_amortised_text`, a theorem on a whole program that follows the text; `thm_cube_text` is the same for Theorem 1.1. Lemma 20.5 has other powers of the logarithm for its times in Lean, and does not state the size of the numbers in its tree (`MAP_SWEEP.md`).
* **What a step pays for** is by reading: a constant number of operations of a word RAM, and a constant number of memory words. The space used *during* an operation is not covered by a theorem.
* **Numbers.** `Corridor.Worst.stored_small` (`RangeLIS/Corridor/SizeMain.lean`) and `DynLIS.CubeOuter.Words.stored_valid` (`RangeLIS/CubeSpace/SizeClosed.lean`) bound the numbers that are stored between two operations, under weak conditions on the
  operations. For ranges the values in the array, positions outside of the array and the numbers of the periods are not bounded there. They do not cover numbers that exist only during an operation, or work that is paid in parts and not finished. The programs of `Corridor`, `CubeTime` and `CubeWorst` consist of the same parts, but have no such theorem of their own.
* **Space.** The bound of `Corridor` and `CorridorWorst` counts the steps spent on what is stored since the last snapshot was made; that nothing older is stored is by reading. In `CubeSpace` the statement itself says that nothing else is stored.
  Giving back memory is free in the cost model. That work which is paid in parts reads only what is never changed and what it has made itself is by reading.
* In the theorems of `Headline/` a few parameters are given to the program, or computed without a charge: `E`, unless it is `⌊√n⌋+1`, and for the whole array `S`, `M`, `Q`, the number of bits of a random number, and the limit for the number of rounds of the walk. In `RangeLIS/PaperText/UniformThe.lean` and `SingleThe.lean` the programs compute them with counted steps, and get at most three natural numbers that depend only on `B`, `ε` and `a`; not all exponents of the logarithms are explicit there. The theorems on
  the size of numbers for these programs are only for Theorem 1.1 and Theorem 9.1 (`cube_stored_uniform`, `cubeA_stored_uniform`).
* `Ram.wholeLIS` uses `Θ(log²(n+B))` random bits, and Theorem 10.2 only `O(log² n)`. `Ram.intervalLIS` has a factor `log(n+B)` more than Theorem 1.3, and at most `n^k` operations.
* In the theorems `Headline.Cube…` no assignment empties a position, although positions may be empty at the start; `thm_cube_empty`, `thm_cube_amortised_empty` and `thm_space_empty` in `RangeLIS/PaperText/` add this.
* The upper bounds `Headline.Cube…` for the whole array are about one run of polynomially many assignments, a number fixed in advance, against an adversary that sees only the lengths. A wrong length is not noticed.
* **Lower bounds: costs are declared.** A structure and an algorithm say themselves what each operation costs, and there is no machine. The theorems without `_reduction` in their names
  assume OMv hardness in declared cost for a class containing the construction for the given structure and charges for **every** allowed parameter choice (`hclass`). For the class
  of *all* algorithms with declared costs the conjecture is false (`RangeLIS.Lower.Infer.not_hard_all`), and the theorems say nothing. **The theorems to read are the reductions.**
  Paper 1 assumes that no uniform randomised word RAM with `Θ(log(n+1))`-bit words (any sufficiently large fixed factor) gets all products right together with probability
  at least `2/3` on each input in worst-case total time `O(n^(3-ε))` including setup, for any fixed `ε > 0`.
  Theorem 11.1 supposes one uniform randomised RAM for all `N ≥ 1`, with `Θ(log(N+1))`-bit words and a fixed polynomial address bound on every run.
  One word can address any input position. Widths are computable in polynomial time, with the array width charged to setup.
  For `kb ≥ 1`, checking that a uniform RAM can implement each whole-array construction within a constant factor of its declared cost is by reading.

**For both papers:** that a Lean statement says what the text says was compared only by AI systems. The constants and the factors `n^ε`, `n^(o(1))` and `log^(O(1)) n` are huge: these are results about growth only.

## Build and check

Install [elan](https://github.com/leanprover/elan). Get this repository; both papers name version `v1` (`git clone --branch v1 https://github.com/Matistjati/dynamic-lis`). In its folder:

```bash
lake exe cache get && lake build   # prebuilt Mathlib, then the main library (paper 1)
lake build Short                   # paper 2
lake build Curve                   # the second proof of its main theorem
scripts/check.sh                   # paper 1: axioms, the definitions behind the statements, work that is not counted
scripts/check_short.sh             # paper 2: statements, axioms and definitions, and quick tests against brute force
scripts/check_short.sh charges     # paper 2: work that is not counted, and arrays that are read in an old state
scripts/check_curve.sh             # the same two for the second proof
scripts/check_curve.sh charges
scripts/check_machine.sh           # builds the theorems about programs of a word RAM; what they rest on, and their axioms
lake comparator                    # they state what Challenge.lean says, and Lean's kernel accepts them (needs bubblewrap)
lake comparator --config=comparator-below.json   # the same for ChallengeBelow.lean
scripts/check_paper.sh             # builds the numbered statements of the text; their axioms, and the list of labels
scripts/check_paper.sh runs        # paper 1: the programs that compute the parameters, and those of Lemma 20.5, against brute force
scripts/check_paper.sh charges     # paper 1: work that is not counted in these programs, and arrays that are read in an old state
lake build Tests                   # the programs of paper 1 against brute force, also with planted errors
```

Lean is `v4.35.0`; Mathlib is pinned in `lake-manifest.json`. On 32 cores the first build of all libraries took 13 minutes. On 8 cores an earlier version took: main library 5.5 minutes, `Curve` 11.5, `PaperText` 6.5, `Machine` 8, `Tests` 4; `Short` was not timed alone. Before that Lean and Mathlib's cache took about a minute, with a fast connection.

Everything may use only the axioms `propext`, `Classical.choice` and `Quot.sound`, the standard ones of Lean; the scripts check this. There is no `sorry` outside the files `Challenge*.lean`, where it stands in place
of the proofs, no `native_decide` and no `axiom`.

Slower, if you want more:

* `scripts/kernels.sh main`, `short`, `curve` and `paper` check the final theorems of paper 1, those of paper 2 with its lemmas, those of the second proof, and the statements in `RangeLIS/PaperText/` with three programs that do not use Lean's kernel.
  With 8 threads each of the four took 2.5 to 4 minutes; an earlier run needed up to 10 GB. `lake comparator --paranoid` uses all kernels that come with Lean for `Challenge.lean`.
* `scripts/check_short.sh full` and `scripts/check_curve.sh full` run the long tests.
* `scripts/run_ram.sh` runs the programs for the RAM on small arrays. It needs `g++` with GMP, 21 GB, and about 9 minutes with 8 processes.

## What to read and what to trust

**For the theorems about a machine: only `Challenge.lean`** (and the statement at the end of `ChallengeBelow.lean`). You must trust its definitions of the problem, of the machine, and of input and output, and you must agree that this machine is a word
RAM. It has no bit operations, multiplication and division take one unit of time, and the words are long, as said above. The programs were made by a translator and a simulation. Neither has to be trusted: the kernel checks their output.

**For the theorems with counted steps**, also all of paper 2, there is more to read:

1. **The statements**, as said under "What to read first".
2. **What a step pays for**, `COST_MODEL.md`. That steps bound the time of a word RAM up to a constant factor is an argument by reading, not a theorem.
3. **That the programs charge for all their work.** `Checks/Charges.lean`, the programs in `Checks/Paper/`, and for paper 2 those in `Checks/Short/` and `Checks/Curve/`, read the compiled definitions and allow only what is on a list with reasons (`Checks/Short/short_known.txt`, `Checks/Curve/curve_charges.md`). They find mistakes; they are
   no protection against deception, and they do not see how large the constant behind one step is.
4. **That all numbers have `O(log n)` bits**, as far as the theorems on the size of the numbers do not say it.
5. **That the program counts at all.** The theorems name their programs, and brute force that returns the number 0 for its steps satisfies the same bounds: `Tests/Short/UniCheat.lean` (`cheat_curve_uniform`). So you must look at the program, or trust point 3.

Besides, for everything here: **Lean**, its kernel, and Mathlib's definitions.

## Layout

```
RangeLIS/Short/           paper 2: the program, the proof and the final theorems; `lake build Short`; start with SHORT.md
RangeLIS/Curve/           a second proof of the main theorem of paper 2, by a longer algorithm; `lake build Curve`; CURVE.md
RangeLIS/Headline/        paper 1: the final theorems with counted steps
RangeLIS/CubeOuter/, CubeBlock/, CubeSpace/    paper 1, whole array: chain of blocks, one block, space
RangeLIS/Corridor/        paper 1, ranges without random bits
RangeLIS/Machine/         the word RAM, the programs for it, the proofs; `lake build Machine`
RangeLIS/PaperText/       numbered statements as the text states them, and the structure of Theorem 1.3; `lake build PaperText`
RangeLIS/BelowHalf/       the earlier result for ranges; paper 2 uses parts of it
RangeLIS/LowerWhole/       lower bound for the whole array
RangeLIS/Lower*/          lower bounds for ranges, and definitions that both share
RangeLIS/, DynLIS/        the rest: kernels, the static structure, search trees, facts about LIS
Challenge.lean, Solution.lean, comparator.json   the theorems about a word RAM: statement and proof, for Lean's comparator
ChallengeBelow.lean, SolutionBelow.lean, comparator-below.json   the same for the earlier result
ChallengeLower.lean, SolutionLower.lean, comparator-lower.json   the same for one reduction of the lower bound
STATEMENTS.md             the final statements with counted steps, of both papers, without the algorithms (generated)
COST_MODEL.md             what a step is
Tests/                    brute force on small cases; many tests also run copies with a planted error, which must fail
Checks/, scripts/         axioms, surface, charges and the other checks, with their expected outputs; Checks/Paper/ for the programs that follow paper 1, Checks/Short/ for paper 2, Checks/Curve/ for its second proof
```

The files are generated from a larger development. Lemmas of the main library that these theorems do not use were removed by a program, and so were comments that only made sense
there. Some names of parts and statements (`K6`, `O7`, `S5`, `F3`, `SO`) are left over from it. The codes in the comments of `Curve/` (`T3`, `R5`) are explained in `RangeLIS/Curve/CURVE.md`.

## The lower bound for the comparator

`ChallengeLower.lean` states `WholeLowerDet_reduction` with all its definitions and imports only Mathlib. Run `lake comparator --config=comparator-lower.json`. The theorems with counted steps do not fit into such
a file: the programs that they are about are too long.

## Licence

Apache-2.0, see `LICENSE`.
