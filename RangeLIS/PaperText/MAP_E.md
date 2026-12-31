# `E*.lean` (E): the first half of "both operations below √n" in Lean

Files `RangeLIS/PaperText/E*.lean`, all accepted by Lean in their present text. Axioms of every theorem: `propext`, `Classical.choice`, `Quot.sound` or fewer. Theorems have the prefix `RangeLIS.PaperText.`; names with `E.` are in the namespace `RangeLIS.PaperText.E`.
The definitions of the text (points, chains, `ch`, frames, `eq:crossing`, patches, ends) are in `EDefs.lean`; `E.ch_eq_score` says that `ch` is the score of the library.

| label | Lean theorem | proved from | difference to the text | time part |
|---|---|---|---|---|
| `lem:file` | `lem_file` | new (all states sorted, `EFileList`); `file_run`, `file_cost`, `file_phases`, `assignS_spec`, `buildS_spec` | none in the statement; also: all positions are in the file between assignments | steps of `buildS`, `assignS`: `≤ 100 n Lg`, `≤ 240 Lg²` per assignment on average in every prefix. For the program of the text, with one record for each element: `lem_file_T` (`GFile.lean`, `MAP_G.md`) |
| numbers in its proof | `E.file_slots`, `E.file_root`, `E.file_node`, `E.slotH_isHeight` | new | none | |
| `lem:event-mask` | `lem_event_mask_a`, `_b`, `_c` (the three cases of `eq:cases`) | DynLIS `grid_monge`, `score_erase_unit`, `point_box` | none | |
| `lem:ends` | `lem_ends`, `lem_ends_pieces`; restricted patches (`EClip.lean`): `E.IsEnds` = "all the properties in `lem:ends`", `E.rowEnds_exact`, `E.colEnds_exact` (`eq:ends` has them), `E.Frame.ByPatch.sub`, `E.RowEnds.clip`, `E.ColEnds.clip` (the clipped ends have them), `E.clip_differs` (they may differ from `eq:ends`) | new | none; explicit constants | `lem_ends_program` (`IEnds.lean`): build `Õ(q+1)`, values and the nearest rows in `Õ(1)` |
| `lem:change` | `lem_change` | new | columns with a feasible row. For **all** ends of the columns with the properties of `lem:ends` | |
| `lem:shared` | `lem_shared`; its proof: `E.first_input`, `E.delta_same`, `E.theta_same`, `E.node_drops`, `E.level_drops` | `BelowHalf.Sel.selGood` | none | the same procedure, with the result of the lemma |
| "Rows without points" | `E.same_scores`, `E.last_best`, `E.enough_rows`, `E.rows_without_points` | new | none | |
| "Pivots as rows" | `E.pivots_inputs`, `E.pivots_delta` | new | none | |
| `lem:live` | `lem_live` (time), `lem_live_base` (start from the one selector of `lem_shared`, for every input, with any first row `l_i`; `none` if `l_i` is behind the last row; weights `ω_i(s) - d`; the frame of the input is `E.rowsFrom`, with `E.rowsFrom_full`, `E.rowsFrom_all`), `lem_live_start`, `lem_live_ask`, `lem_live_change` (1, 5, 8 store operations) | `BelowHalf.Dual.liveGood`, `Sel.coldGood`; the mathematical parts new | none; the readers of the initial values are made by `lem_live_base`. The change by a patch is for **all** ends with the properties of `lem:ends`, exact or clipped (`E.ends_iff`, `E.restricted_change`) | the same procedure, but with a fourth store and other formulas for the contacts. For the procedures of the text: `lem_liveT` (`JLive.lean`, `MAP_J.md`) |
| `lem:contact`, `eq:contact` | `lem_contact_a`, `_b`, `_c`, `E.eq_contact` | new | none | |
| `lem:meeting`, `eq:both` | `lem_meeting_a`, `_b`, `E.eq_both`, `E.upper_state_fails` (the counterexample of the text) | new | none; for **all** ends with the properties of `lem:ends` | part of `Dual.liveGood` |
| `eq:fchange`, `eq:newcontact`, `eq:drops`, first and second kind | `EStep.lean`, `EDrops.lean` (`E.eq_fchange`, `E.eq_drops`, `E.no_first`, `E.no_second`) | new | none | |
| `lem:eight` | `lem_eight_a`, `_b` | new | none; for **all** ends with the properties of `lem:ends` (`E.RaiseC.scores`) | |
| `lem:terms` (a) | `lem_terms_a`, second sentence `lem_terms_a_leaf` | new | none | |
| (b), `eq:loss` | `lem_terms_b` | new | none | |
| (c) | `lem_terms_c` | new | none; factor `2^19 L³` | |
| (d) | `lem_terms_d` | `BelowHalf.partS_spec`, `partS_cost`, `findS_spec`, `incidentS_spec`; new: the terms of the program are exactly those of the text (`E.cross_terms`, `E.part_terms`) | none. "All terms that have a given height as a start or as an end": `lem_terms_d_heights`; "that an event concerns": `lem_terms_d_event` (`MAP_H.md`) | `partS`: `≤ 2^29 L³ (m+1)`; `findS`: `≤ 2^29 L³` |
| `lem:one-leg` | `lem_one_leg` | new | none | |
| `lem:general` | `lem_general_a` (`≤ 1604 S` products), `lem_general_b`; time `lem_general_a_time`, `lem_general_b_time` | new; time `DynLIS.CubeOuter.inner_good` | none in `lem_general_a_full`, `lem_general_b_text` (`MAP_I.md`): build `Õ(m+1)`, at most `1606 S` products. In the older two: build `Õ(m+S)`, `Õ(m+(r+1)(1+2^k))`. The program for an event gets the point that changes and whether it appears (`E.IsEvent`) | as in the text |
| `eq:route`, `eq:below-answer`, "Turning" | `E.eq_route`, `E.eq_below_answer`, `E.turning`, `E.turn_anti` | new | none | |
| `thm:below` | `thm_below`; an adversary with coins of its own: `thm_below_coins` | `RangeLIS.Headline.BelowHalf` (exponent `4/9`, `B` real, positions from 1: `EBelowRun.lean`) | "only compares and copies the values" is by reading. **"Space" is bounded by a number of steps:** `Stores` is the sum of the cells of the file, of the mirror and of the random words, and of the *steps* that made the index in its present epoch and the one before (during an operation also its steps). That a step makes `O(1)` words is by reading. The rest as in the text | steps of the program `rangeLisS` |

Hypotheses are possible: `EExamples.lean` (transfer; the frames of the first and the second legs of a layer, `E.first_full`, `E.second_full`; events as changes, also restricted ones with clipped ends; the inputs of the text; a history), and examples in the files.

## The text's own algorithm answers right (`EAnswers*.lean`)

a section of an earlier version of the text, last paragraph ("then all answers are right"), and part (a) of `thm:below` **for the algorithm of the text**, not for the program of the library. Namespace `RangeLIS.PaperText.Below.Whole`; main theorems in `RangeLIS.PaperText`. The files build on the F files of `F*.lean` (`lem_below_history`, `low_good`, `lem_replay`, `lem_route`, `eq_high_query`, `leaf_right`, `leaf_few`, `low_shape`) and on `lem_file`, `E.eq_below_answer`.

| what | Lean | text |
|---|---|---|
| **main theorem** | `text_answers`: for real `B ≥ 1`, `n ≥ 1`, any array, any adversary (a function of the answers), `t ≤ n^B`: with probability `≥ 1 - n^(-B)` the first `t` operations have right answers | a section of an earlier version of the text, end; `thm:below` (a) |
| the same as an error | `text_wrong`: the probability of a wrong answer among them is `≤ n^(-B)` | |
| adversaries with coins | `text_answers_coins` (uniform coins), `text_answers_mixture` (finitely many adversaries with weights) | "a mixture of such functions" |
| sizes | `textPar n` (`G = R³`, `R` the least power of two `≥ 2` with `R⁹ ≥ n`), `textPar_ok`; `right_nat` for any sizes with (sizes), `R ≥ 2`, `G ≥ R³` | a section of an earlier version of the text |
| the algorithm | `EAnswersDefs.lean`: `find` (the search), `LeafSt`, `routeO`/`routeT` (two routes for a layer), `lowData`, Epoch.start/step/read, `Mem.event` (new epoch after `E` events); `EAnswersRun.lean`: Str.start/assign/ask, `play`, `AllRight` | a section of an earlier version of the text (`Epoch`, `Assign`, `Query`), a section of an earlier version of the text, a section of an earlier version of the text |
| `lem:terms` (d), the search is right | `find_spec`; also `leaf_points` | a section of an earlier version of the text |
| a leaf | `LeafSt.run_spec`, `LeafSt.read_right` | a section of an earlier version of the text, "Leaves" |
| a high rectangle: both routes of each layer satisfy the conditions of `lem:route`, and their profiles are the legs | `layerRoute_ok`, `profAt_right`, `high_right` | a section of an earlier version of the text |
| any query in an epoch, and at any date | `read_right`, `Mem.run_form`, `Mem.read_right` | |
| the file as the outer world | `pts_act`, `pts_run`, `file_facts`, `world`, `world_ok` | `lem:file`, "The true history" |
| the induction | `read_form`, `play_form` | "as long as they have been right, the operations are those of the true history" |
| examples | `some_right` (for `n ≥ 2` some random numbers are right for all operations), `high_occurs` (`n = 2^27`: the outer partition has a high rectangle, with the sizes of the text), `all_occur` (`n = 2^27`, every `χ`, one epoch: a high rectangle and a low one, a log that is not empty, pieces that were built again; that assignments give these events is by argument) | |

**Differences.** (1) At five places a value that the text reads from a structure is taken from its definition (`ch`, `tr` or `rank` of a set of points). Each structure has its own theorems; no theorem puts their programs into this algorithm.

| place | what is taken from the definition | theorem on the structure of the text |
|---|---|---|
| 1. leaf of the outer level, pair in a leaf or a low rectangle of the small piece (`LeafSt.read`) | the short transfer `T(x,z)`, present points. **This is the answer itself: in this case the answer is right by definition**, once the file, the search and `eq:below-answer` are right | `lem_general_a_time`, `lem_piece_time` (f) |
| 2. leaf of the outer level, pair in a high rectangle of the small piece (`LeafSt.read`) | both legs of the pivots, present points; that the best offer is the answer is proved | `lem_general_b_time`, `lem_piece_time` (f) |
| 3. start of every route (`RouteData.start`), also of the two routes of a low rectangle | **the start profiles** `ch(v,(a,·))` at all cuts and at `X`, points at the start of the epoch. So directly after the start of an epoch the legs in `eq:high-query` and the function `q` are right by definition | `lem_static_scores` (`D*.lean`) |
| 4. inside the pieces of a route (`Piece.read`, `applyJ`, `inputJ`) | the value of one term or pivot, its live maxima and best rows, for the stored input and the points of that date | `lem_piece_time` (c), (d), (e); `lem_shared`, `lem_live_base`, `lem_live` |
| 5. birth of a partition (`find`, `x₁`, `z₂`, `layO`; in small pieces `Piece.terms`, `Piece.lay`) | `T₀`, ends of the terms, ranks, layers, points at birth | `lem_terms_d`, `lem_static`; ranks and layers: `BelowHalf.layersS_spec`, `layersS_cost` (library) with `rank_eq`, `layer_mem` (`F*.lean`) |

After its start a route has stored profiles, changed only by the intervals that go through the pieces; the saved states, `q` and the log are stored, too. Outside of the leaves the present transfer is never read. All choices are those of the text (term, layers, pivots, dates of the rebuilds, of `Save` and of the epochs, saved state, rounds).
So nothing is said here about time: `thm_below` has it for the program of the library, `lem_piece_time` for a small piece; `lem_route_event` and `lem_replay` count piece operations.
(2) The limits of "All outcomes" (stop, then answer 0) are not in this algorithm; "in the good case no limit is reached" is by reading. (3) The pivots of a layer are listed in the order that the text demands, by a choice, not by sorting.

## By reading, not in Lean

"It only compares and copies the values"; that a step makes at most a constant number of words (the space); that the steps of the programs are those of the work (cost model of the library, `RangeLIS/CostModel.lean`). `sec:repair`, `sec:random` and the lemmas of a section of an earlier version of the text, a section of an earlier version of the text are not part of this part.
