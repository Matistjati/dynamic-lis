# `D*.lean`: lemma of the text -> Lean

Fourth version: with Theorem 1.1 of paper 1 for every single assignment (`DBack*.lean`, section "Every single assignment"). Last run: all files built in their present text, no `sorry`, axioms only `propext`, `Classical.choice`, `Quot.sound`. What is used here from the sections of `C*.lean`
is proved here (`Legs.split` = lem:cut-split, `ch_monge` = lem:cut-monge, `exists_kernel` = lem:kernel, `exists_rows` = lem:one-point, `dd_convex`), from `CubeBlock/Grid*.lean`.

"Steps" = steps of the library's cost model (`RangeLIS/CostModel.lean`); `lg n = ⌊log₂(n+2)⌋+1`. **In the column "time part" a theorem `…_steps` says two things: the library's program returns the objects of the text, and it needs so many steps.** The program is the library's;
where it is not the procedure of the text, this is said. The lines below are about the first programs, if they do not name `N*.lean`.

| label | Lean theorem | proved from | difference to the text | time part |
|---|---|---|---|---|
| lem:static-scores | `lem_static_scores`; `ch_dbl`, `static_prefers_west` | `CubeBlock.snapGood` (`CubeBlock/Snap*.lean`) | none in content; points have different positions and keys | in steps: `c·lg^e·(m+r+1)` build, `c·lg^e` read. Same procedure (doubling, sparse grid, recursion over the sources) |
| lem:strip | `lem_strip_count`, `lem_strip_r0`, `lem_strip_r1`, `lem_strip_all` | new | none | `lem_strip_steps`: `u(m+1)` build, `u` read in both states, `u(Λ+2)` change with the list of all changed `π(ξ)`. From `stripGood` (`CubeBlock/StripMain.lean`). Program: a tree of kernels, built and changed as in the appendix; the product of two permutations is our own program, as the appendix says (`product_run`, `NProductRun.lean`) |
| the formula for `K`, "marked", "O(S) pieces" | `strip_formula`, `kernel_unmarked`, `marked_count`, `strip_pieces`, `strip_pieces_count` (4Λ+4) | new | none | - |
| (F1) | `F1_change`, `short_length`, `short_strip`, `TT_eq` | lem:strip | none | `F1_steps`: `u(m+1)`, `u(801S+2)`, list of at most `1602S+2`; with the bands: `Cube.short_spec` |
| (F1) and (F2) for the program of thm:cube-amortised | `Cube.scores_ok`, `Cube.theScores`, `Cube.theBuild`, `Cube.score_prices` | the library's `faceShort`, `faceLegs` | see the section below | the same |
| lem:switches | `lem_switches_a`, `_b`, `_c1`, `_c2`, `_c3` | new | none; fewer hypotheses are needed | - |
| "Nodes without marked steps", reading, "O(log N) nodes", "Õ(m) nodes" | `selector_turn`, `selector_corner`, `selector_descend`, `selector_cover` (2log₂N+4), `selector_nodes`, `selector_sources` | new | none | - |
| lem:strip-selector | `lem_strip_selector_build`, `_source`, `_point`, `_count`, `_level`; `selector_point_interval` | new | none; `sees_exists`: the readings that the theorem about steps assumes exist | `lem_strip_selector_steps`: `u(2m_ν+r+1)` build, `u` for a question or one source, `u(4Λ+r+5)` for one point. From `K5.selGood` (`CubeBlock/SelMain.lean`). Difference: the term `r` in the build, because this program writes `θ_κ` for all sources (contained in lem:layer). Without it, `Õ(m_ν+1)`, for the program of the text: `Layer.makeGoodT` (`NSel.lean`) |
| "Full columns need not form an interval" | `full_columns_gap` (smallest example, M=Y=3) | new, `decide` | - | - |
| lem:full | `lem_full`; abstract form `search_full` | new | none | - |
| searches (A), (B) | `layer_first` (A), `searchB_spec`, `layer_later` (B), `all_ge_iff` ("decided by comparing maxima") | new | none | for the program of the text: `Layer.editT_ok` (A), `K8.carry_ok` (B); the first program is in `lem_layer_steps` |
| (eq:step), side ranks, order of the staircases, lengths S and 2S, turns | `eq_step`, `eq_step_feas`, `mem_strip_build`, `stairs_mono`, `strip_len_build`, `strip_len_now`, `exists_strip`, `stairs_turns` (≤ 3m+2r+3) | new | none | - |
| lem:layer (i) | `lem_layer_i` | new | none | `lem_layer_steps`: `u` steps, in both states |
| lem:layer (ii) | `lem_layer_ii`, `layer_sign`, `layer_not_relevant` | new, by induction over the strips with (A), (B) | none for the result; the text's procedure is the function `legsH` | `lem_layer_steps`: `u(S+(r+1)(1+H/S))`, `H = min(800D,m)`; from `sideGood'` (`CubeBlock/BlockAssembly.lean`). **Variant**: strip 1 by a sweep over the sources, strips ≥ 2 by (A), (B). For the procedure of the text: `sideGoodT`, `legsT_spec` (`MAP_N.md`) |
| lem:layer, the printed bounds | **`lem_layer_printed`**: build `u(m_W+1)`, reading `u`, event `u(S+(r+1)(1+D/S))` with its intervals, also events at points that are not relevant | `lem_layer_steps`, `layer_build_total` (803(m+1)), `layer_event_total` | none in the bounds. Hypotheses: antichain, `Λ ≤ 800D`, `S` divides `D`, `rD ≤ m_W` (eq:pivots) | itself; the library's variant, as above. For the procedure of the text: `legsT_spec` |
| lem:layer, the sums in the proof | `lem_layer_time`, `layer_strips`; `pairs_linear` (rg ≤ 801 m_W), `many_pairs` | new | `lem_layer_time` counts one tree for each `ν`, as in the text; it is a sum of the summands, not a theorem about steps | - |
| first legs | `first_leg_turn` | new | pivots become vertices, not points | - |
| app-strip: (eq:node), "Read", collapse, delete a position / a key, product | `eq_node_a`, `_b`, `_c`, `node_inside`, `node_outside`, `kernel_read`, `kernel_collapse`, `delete_position`, `delete_key`; `lem_product`, `build_step`, `build_missing` (`N*.lean`) | new | none | `product_run`. The cited product in `O(m log m)` is not formalised and not used |
| app-strip: `Update`, (eq:psi), (eq:Psi) | `eq_psi`, `cap_max`, `cap_diff`, `cap_min`, `update_psi`, `update_first_rise`, `update_upper`, `update_turn`, `update_outside`, `update_child`, `update_rows`; `halves`, `halves_turn`, `leaf_entry`, `eq_Psi`, `Psi_product`, `new_entry` (`N*.lean`) | new | none | whole change: `lem_strip_steps`. The cost of one node is in `CubeBlock/StripClimb.lean`, not restated here |
| lem:background | `Background.lem_background` (budget, takeover, at most S local events, at most M+1 units) | new | none; the block is a program on the counters | rounds are counted; one unit = `G` steps as in the text |
| thm:cube (a), (b), (c), for the program of the text with the copies in the background | **`thm_cube_program`** | `runW_spec`, `initW_spec`, `Cube.lem_true_history_background`, `cube_budget_le` | see the section "Every single assignment" | the same: every single assignment at most `K n^(1/3) log^C(n+U)` steps, for the named programs `cubePreW`, `cubeAssignW`, `cubeRunW` |
| thm:space | `thm_space`; the counts of the proof: `space_pairs`, `space_structures`, `space_catch_up`, `local_rounds` | `Headline.CubeSpace` | see below | same |
| hypotheses are possible | `layer_hypotheses` (for every layer and event), `second_strip`, `exists_layerStairs`, `exists_kernel`, `exists_rows` | new | - | - |

## (F1) and (F2) as the contract `Scores` (`DScores*.lean`)

`thm_cube_steps_text` (`C*.lean`) takes the structures of this section as a contract: `Scores` (`CTimeCopy.lean`), and `ScoreBuild` (`CPlanDefs.lean`) for their builds.
**`theScores`, `theBuild` (`DScores.lean`) fulfil both** for every `S ≥ 1`, all `M`, `Y` and every `τ ≥ scoreCost M Y = c·(lg(M+Y))^e`; no other hypothesis. `scores_ok` is the same with `∃ c e`.

| price | value | text |
|---|---|---|
| a value | `τ` | `Õ(1)` |
| a change of a short window, and the lengths of its two lists | `b1 = τ·S` | `Õ(S)`; that the lists have `O(S)` entries is `F1_steps`, `card_bands_short` |
| a change of a layer with `r` pivots, scale `D` | `b2 D r = τ·(S+(r+1)(1+D/S))` | lem:layer |
| both builds | `τ·(m_W+1)` | (F1), lem:layer |
| with the parameters of the theorem | `score_prices`: `τ ≤ D log^C(n+U)`, all changes `≤ 5τS ≤ D n^{1/3} log^C(n+U)` | "`Õ(S+M/S)`" |

Programs (named defs): `read1`, `event1`, `build1` (short window), `readA`, `readB`, `event2`, `build2` (layer). They call the library's `shortOps (stripOps domOps)` and `legOps legsProg`; these are the
strips of `F1_steps` and the layers of `lem_layer_printed`. New programs, with their steps: `mergeS` (joins the pieces of the sweep to the bands of the text), `startsS` (changed starts), `tagS`, `fillS`.

* **First legs.** `legOps` turns the block (`turn`, `back` in `CubeBlock/FaceDefs.lean`) on the doubled scale: turned points are odd and turned pivots even. So a point may lie on a line of a pivot, and nothing like
  `Apart` is assumed. `readA` is the first leg itself, in the coordinates of the text.
* **Old states stay readable** after a change: trees with copied paths, new lists, new arrays made with `toArrayL` (their length is paid). No `writeA` outside of builds.
* **Not used**: the theorems `F1_steps` and `lem_layer_printed` themselves, only their programs. The library's theorems about the same programs give the bands and both legs at once.
* Differences to the text: the list of the changed starts is made from the ends of the pieces, not taken from the strip; a search tree over the positions says whether `c` appears or disappears
  (the text gives this with the event); a layer without pivots stores nothing; the age of a layer counts only the events in its window.
* As everywhere in the library, the arithmetic between two ticks is not counted. `build2` does not use the scale (`legOps` does not read the window that `build` gets).
* Checked for unpaid work by another AI system: none in these programs. `F1_steps`, `lem_strip_steps`, `lem_static_scores`, `lem_layer_steps` take the points as a list sorted by position (`gridOf`), and the sorting is not counted; the programs here get this list from the plan (`ScoreBuild`).

## Every single assignment (`DBack*.lean`, theorem `thm_cube_program`)

`thm_cube_program` is `thm_cube_amortised_program` with a bound for every single assignment. No hypothesis is left open. Order of reading: `DBackDefs` (one job; **the header lists what each `defer` reads**), `DBackProg` (the
array), `DBackCube` (named programs, theorem); then `DBackHist`, `DBackTrue` (history with two copies of each block), `DBackRing`, `DBackItem`, `DBackJob` (invariant of a job), `DBackLoop`, `DBackEvent`, `DBackEventS`, `DBackRun`,
`DBackPrice`, `DBackBudget`, `DBackSum` (the sums).

| text (Section 10 of paper 1) | Lean |
|---|---|
| `Round`, external event, local event, order | `roundW`, `outerW`, `innerW`, `orderW` |
| "the job reads only what is never written to again" | `orderW` gets the root of the tree of the cells (`Row`, a change copies a path) and the root of the tree of the tails, not the arrays; a replay gets an entry of the log that is read before `defer`, and its own unfinished copy. Checked by reading; Lean does not check it. The compiled test notices the planted error `cells` (array of the cells in place of the tree), and `roots` and `now` (present root of the tails in place of the stored one), these two only by one history made for them: they are nearly harmless, because a repair computes switches again from the profile and adds nothing up |
| "Let `R` be the number of units that a job has left" | `JobOk`, `round_ok`, `rounds_ok`, `order_ok` |
| "external events never delay the job" | `outerW_spec` |
| "when a new copy takes over, its job is finished" | `innerW_spec` |
| the log is never too long (`M+2` cells) | `job_room`, `JobInv.room` |
| "we have to replace `n'+4t` by `2n'+6t`" | `Cube.lem_true_history_background` |
| `G = Õ(1)` | `cubeBudget`, `cube_budget_ok`, `cube_budget_le` |
| "a copy sees at most `S` local events" | `RepW.age` |

Differences to the text: the docstring of `thm_cube_program`. The two that matter: the budget is a number that the program reads, with a constant from an existence theorem; and for a smaller budget nothing is claimed (then the
log can overflow without a message, and a wrong copy could take over; the test `budget` shows such a log).

### The checks around the program

**Free steps.** All 17 are parameters or the loop of the adversary, which the docstring of `thm_cube_program` names as not counted.

| complaint | reason |
|---|---|
| `cubePreW`: `bits` | as in `cubePre` (add `cubePreW` to its list) |
| `cubeRowBuilder`: `Nat.instLinearOrder` | as in `cubeBuilder`: the larger of two prices, in a type |
| `extPrice` (4), `locPrice` (4): Nat.log, `^`, its two instances | only through `cubeBudget`, **the budget: a number that the program reads and does not compute**. Add `Cube.cubeBudget` to `SPECS`; then `#computes` has to say for `cubeAssignW` and `cubeRunW` exactly `[cubeBudget]`, and for `cubePreW` nothing |
| `rowH`: Nat.log; `orderL`: `^` and its two instances | the parameters `h = rowH c` and `2^h` of the tree of the cells |
| `runW`: `++` (2), "recurses without a tick" | as in `textRun`: the reports for the adversary |

**`defer`.** It is called in `orderW`, `roundW` (and in the default value of a job, slot `0`), `work` in `roundW`, `take?` in `roundW` and `JobW.ready`. The header of `Corridor/Later.lean` says "There are three programs"; with this one there are four.

**Compiled test.** Last run 06:53, both tiers `PAPER BACK NATIVE OK` (full: 2386 reports of small runs and 670 of real ones right). What it notices and what it does not: header of the reference construction.

## thm:space: what the text claims and the theorem does not

`thm_space` has the quantifiers of the text (`∃C ∀B ∃K ∀n,U`, adaptive sequence, `t ≤ n^B`, one event of probability at least `1-n^{-B}` for lengths, preprocessing, every
assignment and the space). It is `Headline.CubeSpace`. The differences are in the meaning of the words:
1. Time is steps of the library's cost model, where a number of any size costs the same. For what is stored between two operations the sizes are bounded by
   `CubeOuter.Words.stored_valid`. The word-RAM theorems were not used here.
2. "Words of space" is `cubeMemory`: the number of *steps* of the preprocessing and of the last three periods. That one step makes `O(1)` words is by reading.
3. That nothing else is stored is `Space.Recent`, a part of the statement; it consists of *equations between values*. By reading: an unfinished job holds only what its paid steps
   made, and no stored function keeps older data alive (a function that holds an old array without using it is equal to one that does not).
4. Giving memory back is free in Lean. The text gives the dropped structure back in parts and counts `Õ(n^{1/3})` for it in each assignment.
5. The space *during* an assignment is bounded neither here nor in the text.
6. `U` is a natural number, the adversary is a function of the reported lengths (with coins: `CubeSpace_coins`).
7. The formal algorithm is the variant of Appendix D of paper 1 (with a branch for late structures), not the procedure of the text.

## Open

No lemma of the list is open. The places where the first program does something else than the text (the build of a strip, the intervals `H_i` in strip 1, the changes of `d_ν`, `θ_κ`, the steps of the searches (A) and (B)) are closed by the programs
of `N*.lean`; `MAP_N.md` lists what is left. The way from the changed values of (F1) to its bands: `Cube.mergeS_spec`, `Cube.short_spec`, and for the list of the pieces `MAP_I.md`.
Theorems that are true, but about an older text: `build_known_a`, `build_known_b`, `build_product` (`DNodeKey.lean`), `update_halves` (`DUpdate.lean`: the second half is `k ≤ k₀+1`, in the text now `k ≤ k₀`), `psi_crossing`, `psi_seam` (`DPsiTree.lean`: for the
older switch tree).

## Files

| file | lines | contents |
|---|---|---|
| `DBackBudget.lean` | The budget of a round is `Õ(1)` |
| `DBackBuild.lean` | The build for a job, from the tree of the cells |
| `DBackCube.lean` | **`thm_cube_program`**: Theorem 1.1 of paper 1 for the named programs, every single assignment |
| `DBackDefs.lean` | The program for one block: log, job, `Round`, order; what each `defer` reads |
| `DBackEvent.lean` | A local event with its job, the invariant of the stored state |
| `DBackEventS.lean` | One event on the stored state, with its steps |
| `DBackHist.lean` | The true history with two copies of each block |
| `DBackItem.lean` | One event on one copy, and what a log says |
| `DBackJob.lean` | The invariant of a job; the log never overflows |
| `DBackLoop.lean` | External events with their jobs, and the loop |
| `DBackPrice.lean` | The budget is enough for the three operations; the steps of an assignment in the budget |
| `DBackProg.lean` | The program for the whole array |
| `DBackRing.lean` | The log is a queue; the tree of the cells |
| `DBackRun.lean` | Preprocessing, an assignment, the run |
| `DBackSum.lean` | The last sums of Theorem 1.1 of paper 1 |
| `DBackTrue.lean` | `lem:true-history` with `2n'+6t` |
| `DBackground.lean` | `lem:background` (Section "Every single assignment: copies in the background") |
| `DBackgroundProof.lean` | `lem:background`: the proof |
| `DBridge.lean` | The scores of the text are the scores of the library |
| `DDefs.lean` | The definitions of Section 3 of paper 1 that Section 8 of paper 1 and Appendix B of paper 1 use |
| `DExamples.lean` | The hypotheses of the lemmas are possible |
| `DExist.lean` | The objects of the hypotheses exist |
| `DExtremal.lean` | Staircases from sets that are closed downwards, and the staircases of a layer |
| `DFull.lean` | `lem:full` (Section "A local event", search (A)) |
| `DFullLayer.lean` | `lem:full` for strip `ν₀` of a layer |
| `DLayer.lean` | `lem:layer`: the structure for the legs of a layer |
| `DLayerDefs.lean` | The definitions of Section 8 of paper 1: relevant points, side ranks, strips, scores, selectors, events |
| `DLayerPairs.lean` | The number of the pairs `(i,ν)` of a layer (Section "Strips", the build in `lem:layer`) |
| `DLayerPrinted.lean` | `lem:layer` with the bounds as they are printed |
| `DLayerStep.lean` | Strips have length `≤ S` (build) and `≤ 2S` (later), and equation (step) |
| `DLayerSteps.lean` | The time part of `lem:layer`: the library's program for the legs, read in the terms of the text |
| `DLegs.lean` | `lem:layer`, property (ii): the procedure `Legs` returns the right intervals |
| `DNode.lean` | Appendix "The matrix of a strip under one change": the tree over the positions and its leaves |
| `DNodeBuild.lean` | Appendix "The matrix of a strip under one change", *Build* |
| `DNodeKey.lean` | Appendix "The matrix of a strip under one change", *Build*, continued, and the first lines of *Update* |
| `DPieces.lean` | Section "The matrix of a strip": the description of `K` by marked steps, and the pieces of `r₀`, `r₁` |
| `DPoint.lean` | One more point, and the steps of a staircase through a position and a key |
| `DProc.lean` | The procedure `Legs(c, ±)` and the searches (A) and (B) of Section "A local event" |
| `DPsi.lean` | Appendix "The matrix of a strip under one change", *Update*: the maximum over the keys `k ≥ k₀` |
| `DPsiNode.lean` | Appendix "The matrix of a strip under one change", *Update*: the matrices of the children |
| `DPsiTree.lean` | Appendix "The matrix of a strip under one change", *Update*: the numbers `δ_j` and the function `Ψ` |
| `DRank.lean` | Side ranks and strips (Section "Strips") |
| `DScores.lean` | (F1) and (F2) for the program of `thm:cube-amortised`: the instance |
| `DScoresBands.lean` | (F1) for the program, 3: from the list of the changed starts to the bands |
| `DScoresCast.lean` | (F1) and (F2) for the program of `thm:cube-amortised`, 1: points in `ℕ×ℕ` and points in `ℤ×ℤ` |
| `DScoresCube.lean` | The prices of the scores with the parameters of `thm:cube-amortised` |
| `DScoresLegs.lean` | (F2) for the program: the structure of a layer |
| `DScoresLegsSpec.lean` | (F2) for the program: what the structure of a layer returns, and in how many steps |
| `DScoresShort.lean` | (F1) for the program, 4: the structure of a short window |
| `DScoresTag.lean` | (F1) and (F2) for the program, 2: is the point there? |
| `DSearch.lean` | The binary searches of `Legs`: `first`, `colLo`, `colHi`, and search (B) in a later strip |
| `DSelCorner.lean` | "Nodes without marked steps" (Section "Selecting the best row"), and the tree over the rows |
| `DSelPoint.lean` | `lem:strip-selector`, *One point* |
| `DSelRead.lean` | Section "Selecting the best row": reading the selector, and the number of the nodes |
| `DSelReadings.lean` | The time part of `lem:strip-selector`: the library's program `selOps` computes the objects of the text |
| `DSelector.lean` | `lem:strip-selector` (Section "Selecting the best row"): what is computed when the structure is built and repaired |
| `DSelectorSteps.lean` | The time part of `lem:strip-selector`: the library's program `selOps` computes the objects of the text |
| `DShelf.lean` | The selector of a strip as a `Shelf` of the library |
| `DShort.lean` | (F1): short windows (Section "The matrix of a strip", last paragraph) |
| `DShortSteps.lean` | The time part of (F1): the program of Lemma "Strip" for a short window |
| `DSpace.lean` | `thm:space` (Section "Every single assignment: copies in the background", paragraph "Space") |
| `DStair.lean` | Staircases: the facts that the text states in Section "Points and staircases", and the split lemma |
| `DStatic.lean` | `lem:static-scores`, from the library's `snapGood` |
| `DStrip.lean` | `lem:strip` (Section "The matrix of a strip", proof in Appendix "The matrix of a strip under one change") |
| `DStripCount.lean` | `lem:strip`: the count `2Λ+2`, and which steps do not change (Appendix "The matrix of a strip under one change") |
| `DStripSteps.lean` | The time part of `lem:strip`: the library's program `stripOps` computes the objects of the text |
| `DSwitch.lean` | `lem:switches` (Section "Selecting the best row") |
| `DSwitchEvent.lean` | `lem:switches` (c): how a switch moves when a point `c` appears in strip `ν` or disappears |
| `DTurns.lean` | "The staircases have `O(m+r)` turns in total" (Section "Strips") |
| `DUpdate.lean` | Appendix "The matrix of a strip under one change", *Update of a node*: correctness |
| `DAll.lean` | All files of `D*.lean`: Section 8 of paper 1, Appendix B of paper 1, Section 10 of paper 1 |

Pointer (message of `C*.lean`, 06:20, not used here): the sizes of the numbers in one copy are in `CSmall{Words,Tree,Score,Copy,Find,Build,Run}.lean`, `CSmall.lean` (namespace `Cube.Sizes`; `copyK`, `local_kept`, `external_kept`,
`build_kept`). Files about the sizes in the states with two copies and a log (`WSt`) must import these and not repeat the names.
