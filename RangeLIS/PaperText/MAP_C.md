# Map of `C*.lean`: lemma of the text → Lean theorem

Namespace of the numbered lemmas `RangeLIS.PaperText`, of the rest `RangeLIS.PaperText.Cube`. "new" = proved directly, not from a theorem of the library.

| Label | Lean theorem (file) | Proved from | Difference to the text | Time part |
|---|---|---|---|---|
| lem:cut-split | `lem_cut_split` (CStaircases) | new | none | – |
| lem:kernel | `lem_kernel` (CKernelThm) | new (the text's induction over unit squares, CKernel) | none | – |
| lem:cut-monge | `lem_cut_monge` (CKernelThm) | new, from `lem_kernel` | none | – |
| lem:one-point | `lem_one_point` (COnePoint) | new, from `gain_dir` | none (three hypotheses are unused) | – |
| eq:profile | `eq_profile` (CChain) | new | none | – |
| lem:profile-interval | `lem_profile_interval` (CChain); "one tail moves": `tail_moves` (CTails) | new | none | – |
| lem:windows | `lem_windows` (CWindows) | new | none | – |
| thm:sampling | `thm_sampling` (CSampling); `Pr` is Mathlib's uniform measure: `Pr_eq_uniform` | new | none | – |
| lem:rows | `lem_rows`, `interval_rows` (CRows) | new | none | – |
| lem:probe | `lem_probe` (CProbe); "the least and the greatest row that are best in the layer": `layer_rows` (CLayer) | new | result: none | not proved as steps; `probe_count` (CExternal): windows and layers that are asked |
| eq:external | `external_spec`; seams: `ext_window_same`, `ext_window_count` (≤ 4), `ext_seams`, `ext_weights` (CExternal) | new | none | counts only |
| lem:J | `lem_J`; "J is an interval": `IsPair.J_interval` (CLocal) | new | none | – |
| lem:bands | `lem_bands` (CLocal; the band is one of the window of the hypothesis); number of bands: `card_bands_short` ≤ 1602 S + 1 (CBands) | new | none | count proved |
| eq:peak | `peak`; "the columns where p is best": `best_columns`, `walkEnd_spec` (CPeak) | new | none | – |
| lem:walk | `lem_walk` (CWalk); pivots `card_allPiv` ≤ 4MQ/S, rounds `cap_le` (CCounts); all tests `local_count` (CBands) | new | none | counts proved |
| thm:block, results | `thm_block`, for the choices and searches of the text, `textOps` (CBlock); `local_spec` (CWalk) | new | **no time bounds**; stored trees: see below | counts of one call: `loc_counts`, `ext_counts` (CCountCalls); the library has step counts for its variant only: `block_good` (`RangeLIS/CubeOuter/Final.lean`); (F1), (F2) belong to `D*.lean` |
| lem:true-history | `lem_true_history` (any operations with the results of thm:block), `lem_true_history_text` (`textOps`) (CTrueHistory, CParams); adversary with coins: `mixture`, `Pr_coins`, `thm_cube_a_coins` (CCoins) | new | "stay within the time bounds" is: at each call the hypotheses of `thm:block` hold (`Call.Good`) | see thm:block |
| cube-cost: parameters, `Q`, bits | `cubePar_S`, `cubePar_sum`, `error_bound` (CParams) | new | none | – |
| cube-cost: calls and builds | `event_calls`, `run_calls`, `builds_le`; lower bound of the sum: `sum_ge` (CTime) | new | none | counts proved |
| thm:cube (a) for the procedures of the text (coverage below) | `thm_cube_a` (CCubeText) | new; no program of the library | without (b), (c); stored trees: see below | no |
| thm:cube-amortised, the sum in its proof, for the procedures of the text | `thm_cube_counts` (CCountCube), `run_counts` (CCountRun) | new | counts in place of the time | counts: first `t'` assignments ≤ `t'·O(n^{1/3} log²(n+U))` probes, seams, rebuilt rows; `e ≤ 2t'` events (calls of `Local`) and `b` builds, `b M ≤ 3 e S` (`builds_exact`) |
| thm:cube | `thm_cube` (CCube), `C = 46` | `RangeLIS.Headline.CubeWorst` | time = steps of the library's cost model, not of a word RAM; the program `cubeSlow` is a variant of the text's algorithm | yes, for the variant |
| thm:cube-amortised | `thm_cube_amortised` (CCube), `C = 46` | `RangeLIS.Headline.CubeTime` | the same, with the program `cubeOps` | yes, for the variant |

**Trust.** Definitions from the text: `CDefs.lean`, procedures: `CAlg.lean`, chain, adversary and true history: `CRun.lean`. That they are the intended ones:
`T_transfer` (CWord: `T` is the transfer of the word of the keys), `len_pts` (CArray: length of the points = brute-force LIS of the array), `lis_toList`
(CCubeList: = the library's `lis`, positions from 1 against from 0), `exists_stair`, `key_lt_iff`, `key_inj`, `key_bounds`, `card_tailsOf`. The hypotheses are
possible: examples in COnePoint and CTime (`GoodHist`, `IsPair`).

## What "the procedures of the text" covers (`textOps`, `thm_block`, `thm_cube_a`, `thm_cube_counts`)

**Covered:** all choices and all searches of `Probe`, `External`, `Local`, the bands, `Walk`, `Event`: windows and layers that are asked, least and greatest
pivot and row, higher and lower state, `q'`, `i`, the short window with the least `α`, the cap, the order in `Event`, the moves of the tails, the builds after
`⌊S/2⌋` local events, `S`, `M`, `Q`, the random numbers, the adaptive adversary. Binary searches are explicit (`bs`, `bs_spec`). `probe` is one fixed choice among
the results that the text allows; it is opened only in `probe_spec`, so the choice does not matter. `textOps.ext` gets the profiles before and after and finds `I`
itself; the text passes `I`.

**Not covered by these four theorems: the stored structures (they are in `CTime*.lean`, see the section "Time and stored trees" below).** A copy in Lean is the list of its point sets and the random numbers. The values that the procedures read are computed
anew from the definitions. So these sentences of the text have no theorem here that says "the stored tree is right after the change":

| Place in the text | What is proved | What is open |
|---|---|---|
| "Changing the copy", windows without `k*` do not change | `loc_none`, second parts of `loc_short`, `loc_first`, `loc_second` | – |
| "Short windows": `O(S)` seams | `loc_short`: ≤ 2 for each band, so ≤ 3204 S + 2 for each window | that (F1) lists them (`D*.lean`) |
| "Layers": ≤ 2 seams for each pivot | `loc_first`, `fst_interval` | that (F2) finds them (`D*.lean`) |
| "The new row": companion trees | rows of a companion ≤ S: `card_newKeys`; all counts hold for tree and companion | that tree and companion together answer as one tree |
| `External`: 4 windows, 2 seams for each tree, interval of pivots | `ext_window_count`, `ext_short`, `ext_first`, `ext_second` (0 seams in the other windows) | that the binary search for `[i₁,i₂]` finds the interval |
| the trees are repaired (lem:switch) | condition (eq:crossing) for the three trees, in every state: `short_crossing`, `first_crossing`, `second_crossing` (CLayer) | to put them into `lem_switch_repair` of `A*.lean`: number the rows `0,…,m-1`; time `τ` of one value |
| (F1), (F2) | nothing here | `D*.lean` |
| preprocessing: tails by inserting points; one tree with versions | `Par.init` starts with the true tails | the insertion |

**Time.** Proved are numbers, not steps, and no cost model is declared: probes that are asked (`Asked`, `callA`; `callA_val`: the counted procedures return what
`textOps` returns), seams of all trees (`Call.seams`), rows of companions and second trees that are built again (`Call.rows`), builds (`builds_le`). One local event:
`Õ(S+M/S)` each (`loc_counts`); one external event: at most `2 lg` probes and `16+24 Q (log₂M+1)` seams (`ext_counts`). Not counted: single values that a walk reads
beside its probes, and the search for `i` in `H_p`. `Call.seams` counts the seams that exist, not the repairs of a procedure.

**Four kinds of work that no count has, and why none breaks the bound** (also in the docstring of `thm_cube_counts`):
(a) `External`: the binary search for `[i₁,i₂]` in the first tree of each layer: `Õ(1)` for each of `O(Q log M)` layers, as much as one probe.
(b) Seams that the text repairs although nothing changes there: `x₁` and `x₂+1` always, the whole list of (F1), two for each pivot. The proofs of `loc_counts`
and `ext_counts` bound these places, not the changes, so the same bounds hold.
(c) Preprocessing: the first `n'` builds and the tails, `Õ(n'M) = Õ(n)`: part (b) of the theorem, not "the first `t'` assignments".
(d) `Õ(1)` for each of the at most `2t'n'` calls: the block, the windows, `k*` into `𝒦`, one moving tail, the array, the report.
This section counts objects. The steps for one probe, one seam, one row, the scores and the build of a copy are counted in the next two sections, by other theorems.

Changed since: `IsPair` has one view and the point instead of two views; `lem_true_history` lost the unused `2 ≤ n` and has `Call.Good` for every call; `thm_block`
also has the probe; `thm_cube` and `thm_cube_amortised` name the programs instead of an abstract structure with declared costs (which would say nothing), and `T`,
`R`, `w` are chosen before `U`.

## Time and stored trees (`CTime*.lean`, task 3)

**One counted program for the whole method**: `initT` (preprocessing, `CTimeInit.lean:96`) and `textRun` (all assignments with their reports, `CTimeRun.lean:28`), in the
monad `Steps` of the library (`COST_MODEL.md`). Its state (`TSt`) holds the array, all copies with their stored trees and score structures, the search trees of the keys and of the tails.

| Statement | Lean | What it says |
|---|---|---|
| thm:cube-amortised with the prices of the text | `thm_cube_steps_text`, `CTimeText.lean:49` | for `τ ≤ D log^C(n+U)`, `B ≤ D n^{1/3} log^C`, plan `≤ D n^{2/3} log^C`: with probability ≥ `1-n^{-B₀}` all reports are right, preprocessing takes ≤ `K n log^{2C+16}`, the first `t'` assignments take ≤ `t'·K n^{1/3} log^{2C+16}` steps, for every `t' ≤ t` |
| the same with free prices | `thm_cube_steps`, `CTimeThm.lean:31` | also: the reports are those of the run of `thm_cube_a` |
| "stored object = value from the definitions" | `RepT`, `CTimeEvent.lean:36`; `IsCopy`, `CTimeCopy.lean:92`; kept by `eventT_spec` (`CTimeEventS.lean:58`), `textRun_spec` (`CTimeRun.lean:93`), `initT_spec` (`CTimeInit.lean:135`) | holds after every event, not only at the end |
| `Probe` | `probeS_spec`, `CTimeProbe.lean:154` | the stored trees give a result that `lem:probe` allows |
| `External` | `extI_spec` (search for `I`), `extCopy_spec` (repairs), `externalS_spec` (`CTimeExtS.lean:36`) | the interval `[i₁,i₂]` is found by binary search |
| `Local` with bands, `H_p`, `Walk` | `locCopy_spec`, `findJ_spec`, `localS_spec` (`CTimeLocal.lean:82`) | |
| "The new row" | `CTimeDuo.lean`, `CTimeNew.lean`; `wt_newKey` (`CTimeRow.lean:73`) | tree and companion together answer as one tree |
| the trees of `Build` | `mkCopy_spec`, `CTimePlan.lean:92` | all trees of a copy in `Õ(M)` probes of values |
| preprocessing: "a point with the key `y` makes `y` a tail …" | `tails_add`, `CTimePre.lean:71` | |
| balanced search tree | `treeDict`, `CTimeDict.lean:94` | the weight-balanced trees of the library, `O(log Y)` steps |

The repairs use the program of `lem_switch_repair` (`A*.lean`; `ADefs`, `ADefsRows`, `ASwitch*.lean` are copied without a change).

**No hypothesis stays in the final theorem** `thm_cube_amortised_program` (next section). `thm_cube_steps` and `thm_cube_steps_text` keep the contracts as arguments: `Scores` ((F1), (F2)), and `Builder` with `Dict`, or `Planner`.
`idealScores` and `contracts_ok` test only that the fields of the contracts fit together; they have no programs, and the lists of (F1) there are too long for the price `B`.

**Differences from the text:**
* The rows of windows are arrays that are written in place. So `externalS` searches for the interval *before* it writes if a point disappears. The text changes first and searches afterwards in the old version, which
  is right for its structures, because they are changed by copying paths. Inside a layer the trees are copied by paths here, too, and `extLay` has the text's order.
* The walk has the cap `4SQ+S+2` as a number in the program; after a round it looks up the stored layer of the returned pivot (`lookL`), which the text does not say.
* `External` finds `I` itself from the moved tail; (F2) is promised only for the first `S` local events after a build (parameter `ag`), as in `lem:layer`.

## `Build` as a program, and the final theorem (`CPlan*.lean`, task 4)

| Text | Lean | What it says |
|---|---|---|
| **thm:cube-amortised** | **`thm_cube_amortised_program`**, `CPlanThm.lean` | `∃ C, ∀ B₀ ≥ 1, ∃ K, ∀ n ≥ 2, U, ∃ Q`: for the named programs `cubePre` and `cubeRun`, with `Q·⌈log₂(1600M)⌉ ≤ K log² n` fair bits: with probability ≥ `1-n^{-B₀}` all reports are right, preprocessing takes ≤ `K n log^C(n+U)` steps, the first `t'` assignments ≤ `t'·K n^{1/3} log^C(n+U)`, and `RepT` holds after every `t' ≤ t` |
| `Build` without the trees | `planP`, `planP_spec`, `planner`, `CPlanPts.lean` | fulfils the contract `Planner` in `planPrice` steps |
| "Find `β₁, β₂, …` by binary search with `T₀`" | `cutS`, `piecesL`, `CPlanCuts.lean` | the cuts of `lem_windows` |
| the windows of a scale | `windowsL`, `CPlanWins.lean`; `rowP`, `scalesL`, `CPlanRow.lean` | `(β_{j-1},β_{j+1}]`, or `(0,Y]`; all scales `S·2^i ≤ M` |
| "compute the ranks", point by point in the order of the positions | `rankL_spec`, `CPlanRanks.lean` | search tree of the tails |
| "if at most m_W/D points have the rank given by `χ_q`, build a layer" | `pickL_spec`, `CPlanRanks.lean` | exactly `layer P₀ W D χ_q`; `P_D` by doubling (`powS`) |
| the first structures for the scores | `ScoreBuild`, `CPlanDefs.lean`; `theBuild` (`D*.lean`, `DScores.lean`) | |
| "draws random bits once, in preprocessing" | `drawS`, `CPlanCoins.lean` | reads every bit once; the numbers are uniform (`coinsEquiv`, `Pr_equiv`) |
| the prices | `cube_prices`, `CPlanPrices.lean` | the exponent does not depend on `B₀` |

`T₀` is read from the library's structure (`Corridor.kerBuild`, by `lem_static` of `A*.lean`), not from the cited one. `DScores*.lean` and the other `D*.lean` files are `D*.lean`'s, copied without a change; `A*.lean` are `A*.lean`'s.

The structures for the scores are the library's variant of those in the text (`lem_layer_steps`, `F1_steps` of `D*.lean`).

**Not counted:** the adversary and the list of its reports; the parameters `S`, `M`, `n'`, `Q`, the number of bits, the cap of the walk; the input array itself; arithmetic and array reads between two ticks. That there are
only `O(1)` of them between two ticks is not a theorem. A step may handle a number of any size, and nothing is said about the memory.
**Not claimed:** the bound for every single assignment (Theorem 1.1 of paper 1, `sec:background`).

## The compiled run (tests, no theorem)

`cubePre` and `cubeRun` are `noncomputable` because of the prices and of `S = ⌈n^{1/3}⌉`.

* The programs themselves, with the constants of the text: no wrong report in 1442 assignments (`n` from 27 to 4096, seven kinds of arrays, `Q = 3`, an adversary that reads the reports). Here the short windows answer nearly everything, because a scale has several windows only for `S > 400`.
* With small constants in the plan of a copy: after every event the tails, the searches and each stored tree are right (3020 assignments, 5817 events, `S` from 2 to 6). All parts occur: layers whose value no short window has, bands, walk, each kind of column, companions, builds after
  `S/2` events, `External` with both signs and through several blocks.
* Eleven planted errors are noticed. One case (`kind = 7`) is made by hand: only the column for `H_p` finds the interval. In 5817 random events this did not happen.
* No array is read outside of its bounds with a use of the value. The reference construction lists the places where a test of a bound fails and why each is harmless.
* Steps for one assignment, `Q = 3`: 3.3·10⁶ (`n = 27`), 4.4·10⁶ (64), 7.8·10⁶ (125), 9.4·10⁶ (216), 13.0·10⁶ (1000), 15.1·10⁶ (4096), so 0.9 to 2.2·10⁶ times `S` in all runs with `U = 20`. Most of it is `build1` (short windows): about 4·10⁴ steps for each of the `S·m`
  units at `n = 1000`, that is near `log₂⁴ Y`.

## The size of the stored numbers (`CSmall*.lean`)

`cube_stored_small` (`CSmall.lean`): for `n ≥ 2`, every array with `Small n U`, every legal adversary, **every outcome of the random bits** and every number `t` of assignments, all numbers in the state of `cubePre`/`cubeRun` are at most `(n+U+Q+2)^16`.
`cube_stored_bits`: if `Q ≤ K log n` (as in `thm_cube_amortised_program`, same `K`), at most `(n+U+2)^c'` with `c' = 16(⌈|K|⌉+1)`, so `O(log(n+U))` bits.

* The list: `Sizes.state` (`CSmallWords.lean`), every type by its constructor with a name for every field, `warningAsError`; no field is left out.
* No number needs good random bits. Weights are not stored; an age is at most `⌊S/2⌋` by the test in `eventT`; switches, companions, bands, `H_p` and the ends of the moved intervals come out of searches or cuts in fixed ranges.
* One copy (for `D*.lean`): `copyK b m k`, with `local_kept` (`k → k+1`), `external_kept` (`k`), `build_kept` (`0`); one tree of tails or keys: `Keys`, `moveT_kept`.
* `cube_stored_events`: the same bound for the whole state after each single event, also between the deletion and the insertion of one assignment (`Sizes.cubeEvents`; `cubeEvents_last` ties them to the run). Left: numbers inside of one event and inside of preprocessing.
* `Sizes.cell0` (`CSmallCell.lean`): cell `0` is never read; `cell0_needed`: the hypothesis on it cannot be dropped.
* **One condition says less**: the two functions of a strip (`Nums.eye`); one captured array is reached only by reading, see `CSmallWords.lean`.
* **Open:** a bound for the lengths of lists and arrays; by reading each cell is made by a paid step.
* Tests: smoke/Tests/PaperCubeSizes.lean (15 states or parts of a state with one number too large; the hypotheses hold together; axioms) and smoke/Tests/PaperCubeFields.lean (types, fields and conditions found by a program; three planted errors).

## The size of the stored numbers, copies in the background (`CSmallBack*.lean`)

For `D*.lean`'s program of Theorem 1.1 of paper 1 (`cubePreW`, `cubeRunW`). `cubeStatesW`: all whole states of a run, after preprocessing and after every single event of `t` assignments.

* `cubeW_stored_all` (`CSmallBack.lean`): **every outcome of the random bits**, every legal adversary, every `t`: all numbers but `unpaid` are at most `(n+U+Q+2t+2)^16`. `t` is in the bound because for bad outcomes the log could overflow and entries could be read twice; then neither `cnt` nor `M` bounds `len` and the ages.
* `cubeW_stored_small`: for `t ≤ n^B₀` at most `(n+U+2)^c'` for every outcome; and with probability `≥ 1-n^{-B₀}` all that `thm_cube_program` says **and** all numbers, `unpaid` included, are at most `(n+U+2)^c'`. One theorem, so no union bound; the test derives the statement of `thm_cube_program` from it (for arrays with the hypothesis on `a[0]`).
* The list: `Sizes.stateW B D` (`CSmallBackWords.lean`); `D` is the bound for `unpaid`, `⊤` is no condition. All cells of the array of a log, also old entries. The one field without a condition is the sign of a logged event.
* Invariant of a job for every outcome: `jobK` (`CSmallBackJob.lean`): age of the copy to come plus `len` is at most the number of events. On the event of the theorem: `states_rep`, `unpaid_le` (`CSmallBackGood.lean`), `unpaid ≤ cubeBudget·(M+1)`.
* **Open:** a bound for `unpaid` for outcomes outside of the event (the prices are proved for right copies only); the part of an unfinished copy that the machine has at a moment, with the numbers of the stopped program; numbers inside of one event and of preprocessing; the lengths of lists and arrays.
* That cell `0` is never read is by reading for this program; `cell0` is about `cubePre`, `cubeRun`.
* Tests: smoke/Tests/PaperCubeBackSizes.lean, and smoke/Tests/PaperCubeFields.lean (now for both lists).
