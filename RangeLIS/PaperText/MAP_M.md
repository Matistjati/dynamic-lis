# Static scores, T₀, the build of a copy, and the whole programs for the whole array: from the text to Lean (`M*.lean`)

Sources: `RangeLIS/PaperText/M*.lean` (27 files).
Namespaces: `RangeLIS.PaperText` (`MSide`, and the two theorems of `MWhole`), `RangeLIS.PaperText.Cube.Static` (`MStatic*`, `MBuild`), `RangeLIS.PaperText.Cube.Whole` (`MParts*`).
The middle source is `i₀` in the text and `m` in the theorems. "Steps" = steps of the library's cost model.

## 1. Lemmas

| Label | Lean theorem | Proved from | Difference to the text | Time part |
|---|---|---|---|---|
| lem:static | `lem_static`, `lem_static_Y`, `lem_static_ranks` (AStatic); `Static.rankArray`, `Static.ask_ranks`, `Static.static_structure`, `Static.phi_counts` (MStaticT0) | `Corridor.kerAt_val`, `kerBuild_cost`, `kerAt_cost`; `wQuery_correct`, `wBuild_cost`, `wQuery_cost`; the rest new | none in the procedure. The structure for static range-LIS is our own and not the cited one; Section 21 of paper 1 says so | proved in steps: 300(m+1)L², 300 L |
| lem:grid | `lem_grid_quad` (MSide), for the coordinates `4j`, `4j+2` | `lem_grid_of`, the proof of `lem_grid` | none. (`lem_grid` in AGrid is for the old coordinates `2j`, `2j+1`) | size of `V`: `Static.grid_card` |
| lem:side (a) | `lem_side_a`; for the program's `V`: `Static.side_mono` | `chain_monge` (lem:cut-monge) | none; true for every `u` | - |
| lem:side (b) | `lem_side_b`; for the program's `V`: `Static.side_link` | `lem_grid_quad` | none | - |
| lem:side | `lem_side` (both parts); `prefers_compared`, `side_place` | - | none | - |
| eq:stands | `Static.Has.stands` | `Static.side_link` | none | - |
| lem:static-scores | `Static.lem_static_scores_text` (= `lem_static_scores`), for the program `Static.staticT` | `K4.snapGood` | none | proved in steps: c·lg^e·(m+r+1), c·lg^e |
| thm:cube-amortised | `thm_cube_amortised_text` (MWhole) | `Whole.cube_amortised_program` | see `thm_cube_amortised_program` | proved in steps |
| thm:cube | `thm_cube_text` (MWhole) | `Whole.cube_program` | see `thm_cube_program` | proved in steps |

## 2. Appendix C of paper 1, sentence by sentence (names in `Static`; the program is `staticT`)

| Sentence | Lean | Difference |
|---|---|---|
| coordinates `4j`, `4j+2`; relations stay; all positions and keys differ | `quad_rel`, `ch_quad` (MSide); `four_eq`, `four_relations`, `terminals_apart` | the program doubles twice |
| terminals, `anc(j)`, `V` | `terminals_text`, `anc`, `Grid`, `mem_grid` | none |
| `V` has O((m+r) log(n+U)) elements | `grid_card` | explicit: (r+2m)(lg n+1) |
| `V` in an array, by position and then by key | `arrayOf`, `grid_sorted` | none |
| `W(u)`, `Σ(u)`, `u-(1,1)` come before `u`; `Σ(u)` is directly before `u` | `before`, `south_right` | none |
| the position of `W(u)` is the largest element of `anc(j)` below `u₁`, noted when `V` is made | `west_right` | none |
| places found by binary search | `place` | none |
| "prefers west"; the scores are compared only if both are defined | `PrefersWest`, `side_compared`, `test_right`, `test_text` | none |
| references, value, "stands for" | `Stands`, `stands_iff` | none |
| what a node gets, the two properties | `Has`, `Node` | none |
| the first references; at a point; at a pivot | `first_references`, `at_point`, `at_pivot`, `link_has`, `top_right` | if `W(u)` or `Σ(u)` does not exist, the text takes `(∅,0)` and the program the place of some other element of the array. `Has` says nothing about this reference, so no result depends on it |
| continue a reference into `F⁻`, `F⁺` | `continue_text` | none |
| one pass, both cases, what is appended and stored | `one_step`, `node_right` | none |
| a score without meaning is not used | `node_right` (`K4.CellOk` speaks only of `p_{i₀} ≤ u`) | none |
| the recursion goes on with both halves | `AllNodes`, `recursion_right`, `build_nodes` | a half without sources is a node without array; it gets its list, costs one step more, and does nothing |
| time: r nodes, levels, `\|V\|` elements on a level | `pass_time`, `levels_le`, `level_size`, `recursion_time` | none |
| reading at `u ∈ V` | `ask_text`, `ask_right`, `ask_time`, `score_in_grid` | the numbers λ are added on the way back |
| reading at any other vertex | `last_text`, `probe_text`, `best_text`, `read_text` | the program reads so for every vertex, also for `u ∈ V` |

## 3. `lem:static`, its proof

| Sentence | Lean | Difference |
|---|---|---|
| ranks 1..m; `B[i]` is the index of the height with rank `i` | `cellsOf`, `ranksOf`, `rankArray` | from 0 in the program |
| two binary searches find the ends | `search_counts`, `ask_ranks` | none |
| the structure for static range-LIS answers | `static_structure`: build 110(m+1)(log m+1)², question 7(log m+1) | our own structure |
| `φ(s)`; LIS(B[l..r]) is the number of `s` in `[l,r]` with `φ(s) > r` (Section 21 of paper 1) | `phi`, `phi_counts` | none |

## 4. `Build` and "The build of a copy" (Section 8 of paper 1), `lem:windows` in the program

| Sentence | Lean | Difference |
|---|---|---|
| build the structure for `T₀`; `𝒦` := the keys | `planP`, `readT`, `insK_spec` | the keys go one by one into the search tree |
| for each scale `D = S, 2S, …` | `scalesL_spec` | none |
| find `β₁, β₂, …` by binary search with `T₀` | `cutS_spec`, `piecesL_spec` | none |
| the points are sorted once by keys; the intervals take theirs from the front | `planP`, `spanL_spec`, `piecesL_spec` | none |
| a window gets the points of one or two intervals and sorts them by position | `windowsL_spec`, `Static.window_two`, `Static.window_points` | none |
| ranks, point by point | `rankL_spec` | none |
| if at most `m_W / D` points have the rank given by `χ_q` | `pickL_spec` | a layer that is not built is stored as a layer without pivots |
| matrix, legs: static scores, strips, selectors | `Cube.scoreBuildT` (`N*.lean`), `Static.legs_use_static`, `Cube.legsT_use_static` | none in the static scores; the rest is in `MAP_N.md`, `MAP_I.md` |
| side rank `1+ch((0,0),c-(1,1))`, read from static scores with the source `(0,0)` | `Static.side_rank_text`, `Static.side_ranks_static` | ranks from 0 in the program |
| switch trees; first and second tree | `mkShort_spec`, `mkLay_spec`, `mkWin_spec`, `mkCopy` | all trees are made after all scores |
| the sum of `m_W+1` is O(M); the build takes O~(M) | `sum_windows`, `planP_spec`, `Whole.cube_build_le` | none |
| the build of a copy in the background | `rowBuilder`, `planP_eq`, `listW_eq` | the points come from the tree of the cells |

## 5. The whole programs `Whole.cubePre/cubeRun partsT`, `Whole.cubePreW/cubeAssignW/cubeRunW partsT`

The docstrings of `thm_cube_amortised_text` and `thm_cube_text` (MWhole) have the whole list: what is trusted, what is not counted, all differences.

| Text | Lean | Difference |
|---|---|---|
| `u(t)`, `r₀(t)`, `r₁(t)` "by binary search in the sorted list of the pieces" | `K7.bothS`, `K7.lookS` (NSearch) | two sorted arrays of the changed steps, falling and rising columns, one binary search in each. Same values, same time |
| points of a strip by side ranks | `Layer.piecesT` (NBuild), `Layer.buildT_inside` (MInside) | one cell more than strips; so no read is outside |
| budget of the background | `Whole.cubeBudget partsT c Q` | the two constants `partsT_k`, `partsT_e` come from an existence theorem; they do not depend on `n`, `U`, `Q` |
| numbers have `O(log(n+U))` bits | `cubeT_stored_bits`, `cubeT_stored_events`, `cubeTW_stored_small`, `cubeTW_stored_all` | hypothesis on cell 0; not: numbers inside of an event, lengths of arrays |

If `W(u)` or `Σ(u)` does not exist, the program stores the place of another vertex of the array where the text has `(∅,0)`; no result depends on this reference.
`u(t) = ∞` never happens in the search (A): at the last column `t₁` a chain of length 1 always appears or disappears. The program has the branch, and no run reaches it.

## 6. Not counted as differences

Names; doubled coordinates; constants; numbers from 0; `-2` for "does not exist"; lists for sets; a node without sources; all trees after all scores; the columns `0..β` in place of `[α,β]`; the companion is empty after a build.

## The sizes of the stored numbers: proved for `partsT`

| Theorem (`RangeLIS.PaperText`) | For | Says |
|---|---|---|
| `cubeT_stored_small`, `cubeT_stored_events` | `thm_cube_amortised_text` | all stored numbers are at most `(n+U+Q+2)^16`, for **every** outcome of the random bits, after preprocessing and after every single event |
| `cubeT_stored_bits` | the same | the same in bits, `O(log(n+U))` |
| `cubeTW_stored_all` | `thm_cube_text` | for every outcome: at most `(n+U+Q+2t+2)^16`, but for `unpaid` |
| `cubeTW_stored_small` | `thm_cube_text` | with probability at least `1-n^(-B)` everything that `thm_cube_text` says **and** all numbers, `unpaid` included, at most `(n+U+2)^c'` |
| `Whole.Sizes.cell0`, `cell0_needed` | amortised | the program never reads cell 0; without the hypothesis the size theorem is false |

* **Hypothesis**: cell 0 of the array is empty or at most `U` in absolute value. Positions begin with 1, so it is no part of the input; but the array is a part of the state. That the program never reads the cell is proved for the amortised program and by reading for `cubeRunW`.
* **Left out**: numbers that exist only inside of an event or of preprocessing; the part of an unfinished copy that exists at a moment; **the lengths of lists and arrays**; the parameters and the budget. A citation must say so.
