# `F*.lean`: from the text to Lean

Files: `RangeLIS/PaperText/F*.lean`, 47 files without `FTime*` and `FWhole*` (see the last two sections), each at most 300 lines, no `sorry`. Namespace `RangeLIS.PaperText.Below`. Compared with the text by an AI system that had not written it: all 13 labels say what the
text says. "New" = proved here from the definitions of the text; the only facts of the library used there are those on `WaveLIS.score` (join, split, Monge, one point), through `ch_eq_score`. Names in the last column are relative to `RangeLIS.BelowHalf`.

| Label | Lean theorem | Proved from | Difference to the text | Time part |
|---|---|---|---|---|
| lem:piece, all of (a)-(f), **for the program of the text** | **`lem_piece_text`** (`KText.lean`), `lem_piece_life` (`HPieceLife.lean`: a whole life, at most `S` events) | `pieceT_text`, `MAP_K.md` | none | **proved**. The next lines are about the library's piece `pieceOps innerK` |
| lem:piece (a), (b) | `lem_piece_time`, `lem_piece_numbers` | `Piece.pieceGood`, new (numbers) | none; one constant for all parts | **proved**: steps of the counted program, `u(m+S)` and `3uS` |
| lem:piece (c) | `lem_piece_c`, `lem_piece_time` | new; time `Piece.pieceGood` | none | **proved**: `u` steps |
| lem:piece (d) | `lem_piece_d`, `lem_piece_time` | new; time `Piece.pieceGood` | none | **proved**: `u` steps |
| lem:piece (e) | `lem_piece_e`, `lem_piece_time` | new; time `Piece.pieceGood` | none | **proved**: `u` steps |
| lem:piece (f) | `lem_piece_f`, `lem_piece_time` | new; time `Piece.pieceGood` | none | **proved**: `3uS` steps |
| eq:layercost | `eq_layercost` | new | constant 5 | none |
| lem:union | `lem_union` | new | none | none |
| lem:ties | `lem_ties`, `lem_ties_interval`; procedure `Ties`: `tiesProc_eq`; vote: `vote_eq` | new | true in every state, not only the lower one | in `lem_piece_time` (c) |
| eq:profile-step | `eq_profile_step` | new | none | none |
| lem:route-inputs | `lem_route_inputs`; `reads_of_inputs` | new | the conclusion is `InputsOk` (at most `S` inputs, order of the starts, monotone, eq:inputs). `lem_piece_time` asks for `Piece.Reads`, which also has a price for one reading and the range of the starts; `reads_of_inputs` gives it from `InputsOk` and readers with a price | none; "can be read in `Õ(1)`" is a hypothesis of `reads_of_inputs` |
| lem:route | `lem_route` (right; `built·S + age` = events), `lem_route_event` (returned intervals; operations ≤ `Π_c`) | new | see time | the numbers of tickets, operations and rebuilds are proved, and the price of each is `lem_piece_time`. The total time, with stores, static scores and rebuilds: `lem_route_time`, see the last section. The library has another division: `Route.Family.build_spec`, `push_spec`, `Route.Duo.build_spec`, `push_spec` |
| lem:route, **for the small piece of the text** | `lem_route_text`, `lem_route_text_side` (`HRouteSum.lean`), `source_last` | `lem_piece_text` | none; build `Õ(m+gS)` for `g ≥ 1` | **proved**, for every `k` the first `k` events together |
| lem:tiling | `lem_tiling`, `lem_tiling_single` | new | none; `R ≥ 2` for the last sentence, as in eq:sizes | none. The library has at most `25R` pieces and keeps the first fine piece (`Route.cutsOf_spec`, `Route.phase_price`) |
| lem:artificial | `lem_artificial` | new | none | none |
| lem:drops | `lem_drops`, `drop_or`, `drops_card` (≤ 257H) | new | none | none |
| lem:input-change | `lem_input_change` | new | none | none |
| "No piece is built again …" | `LowData.no_rebuild` | new | none | none |
| lem:replay | `lem_replay` | new | none in what is returned | proved: fewer than `G` rounds, at most `2g` piece operations in each; the price of each is `lem_piece_time`. The total time: `lem_replay_time`, see the last section. The program of the library (`Route.Low.ask_spec`) saves by the value of `q`, not by drops |
| lem:bad-ranks | `lem_bad_ranks` | new | none | none |
| lem:one-pair | `lem_one_pair` | `Odds.bias`, `Odds.tail` | none | none |
| lem:below-history | `lem_below_history` | new, with `lem_one_pair` | the file is any deterministic one with the properties of lem:file (`World.Ok`) | none |
| low rectangle of the outer level | `low_shape` (starts `x₁,…,μ-1`, ends `μ,…,z₂`), `low_data` (it is a `LowData` with all conditions) | new | none | none |
| outer leaf | `leaf_right` (lem:piece (f) for it), `leaf_few` (at most `2S²` points at every date) | new | only the value; the steps are in `lem_piece_time` | none |
| "all high rectangles are good … " for all parts at once | `below_right` | new | with probability `≥ 1-n^(-B)`, on the true history, for epochs that begin at any date: LowQuery, eq:high-query and the routes are right. The leaves are not in it (`leaf_right`), and no answer of a run | none |
| "then all answers are right, by induction" | `right_answers`, `all_right` | new | the procedure is a variable; that its reads are right on the true history whenever both grids are good is the **hypothesis `reads`**. No F-file defines the assembled algorithm (outer lookup, epochs, the file of lem:file as a `World`) | none |
| eq:pairs | `eq_pairs`, `lem_tiling` | new | constants 3 and 14 | sum only |
| eq:high-query | `eq_high_query`, `first_leg_turned`, `layer_sources`, `layer_sources_turned`, `pivots_le` | new | none | at most `R³` pivots in a layer (`layer_sources`); the `Õ(R³)` steps: `high_query_time`, see the last section. The library has `Frame.highGood` (another division) |
| eq:sizes, table of the costs, `S ≤ 16n^(4/9)`, choice of the sizes, `n ≥ 2^26` | `Sizes.basic`, `cost_table`, `sizes_of_R`, `cost_S`, `choice_of_sizes`, `least_n` | new | none | whole algorithm: `Scale.*`, `Frame.epoch_good`, `Frame.final_resources` |

## Translation to the library

Small pieces have the same coordinates in both. `ch_eq_score`, `strip_tr` (scores), `rank_eq`, `layer_mem`, `cert_of_good` (layers, good pairs), `entries_high` (the high rectangles of the program `partS` are those of the text), `Piece.covered`, `Piece.turns`,
`Piece.out_iff`, `Piece.wins_iff` (hypothesis and results of the contract). The routes, the replay and the outer level were proved directly, so their translation is not needed for what is computed.

## Definitions, and where they are checked

`FDefs` (points, chains, `ch`, `tr`, events, rank, layer, probability), `FTermsDef` (partition, good), `FPieceDefs` (reading, vote, procedure `Ties`), `FWave` (ticket, wave, state), `FRouteDefs` (procedure `Route`), `FReplayDefs` (`Save`, `LowQuery`), `FTilingDefs` (cuts, paths),
`FHistory` (adversary, true history, "in use"). Small examples in `FDefs`, `FArt`, `FTilingDefs`, `FCost`, `FExamples`.
The conditions can hold: `good_exists` (for `n ≥ 2`, `B ≥ 1` in *every* world, against every adversary, some random numbers are good in both grids), `low_good_exists` (then `AllGood` of `lem_replay` holds for all low rectangles and epochs), `conditions_hold` (also with a high rectangle in the partition).

`E*.lean` defines points, chains and terms separately (`E.Term`; here `Below.Term`). What is needed here is proved here again (`terms_unique`, `best_offer`, `layer_anti`), so nothing is missing.

## Running times of the procedures of the text (`FTime*.lean`)

The programs are written in the counted monad `Steps`, over the operations of the library's small piece (`Kit`; the real one is `kitT = pieceOps innerK` with lazy stores, the program of `lem_piece_time`). They are whole programs: no prices are
added by hand. (Exception: in `lem_route_time` for *any* paths the pieces and the test `on` are parameters, see the row on the division.)
**Order of the points.** The programs get the points of a route in the order of their slots. The file and the partition keep this order, and an epoch lists its points once, in `Õ(n)` steps; a route does not sort.
**Static scores** (`staticT`, `staticT_good`): the coordinates are doubled, as in the proof of lem:static-scores, so a point may share a slot or a height with a source.
`u = polylog c e n Q c₀ = c·lg(n)^e·(Q+1)²·(c₀+1)`, with `c`, `e` before all other variables. `S` is the size of the pieces, `g` the number of pieces of a route, `m` the number of points at birth.

| Text | Lean theorem | What it says | Difference to the text |
|---|---|---|---|
| lem:route, build `Õ(m+gS)` | `lem_route_time` (`FTimeMain`) | `≤ u(m+(g+1)S)` steps, static scores and stores included | `g+1` for `g` |
| lem:route, event `Õ(S+Π_c)` on average | same | *every* sequence of events since the birth: `≤ 1+Σ u(S+g+Π_c)`, rebuilds, stores and inputs of new pieces included | the term `g`: an event looks at each piece once to find those with its slot (the text does not say how they are found). `g = O(S)` in all uses |
| lem:route, reading `Õ(1)` | same | the value read is `ch(v,(X,z))` for the present points, `≤ u` steps | none |
| lem:route, returned intervals and tickets | `lem_route_time_event` (`FTimeTiling`) | what the counted event returns | of the tickets only the pieces are stated here; what a ticket does: `ticketsT_spec`, `Moved`, used in `lem_replay_time` |
| "Since `R⁴ ≤ S`, an event takes `Õ(S)`" | `lem_route_time_tiling` (`FTimeFit`) | program `sideT` from the list of the sources: birth `≤ u(m+R³S)`, events `≤ 1+Σ (uS in the range, 1 outside)`, reading `≤ u` | none more. The main cuts, the pieces and the test "is this piece on this path?" are computed and counted (`divideT`, `divideT_spec`: those of the text, `≤ 2000R⁴` steps; `onT_spec`) |
| a section of an earlier version of the text, both routes of a layer | `layer_routes_time` (`FTimeLayer`) | one program `twoT`/`twoEv`/`askTwo`, for every layer of every high rectangle of the outer partition: start `≤ u(m_*+R³S)`, events `≤ 1+Σ (uS in the span, 1 outside)`, and all profiles are right: the hypothesis `PivotSim` of `high_query_time` | the pivots are given by increasing heights |
| the conditions of lem:route hold there | `layer_row`, `layer_given`, `turned_given`, `twoGood_of_hist` | for the pivots *and* for the turned pivots all conditions of `lem_route_time` hold | none |
| low rectangles of the outer partition | `low_given`, `low_rectangle_time` (`FTimeFit`) | all conditions of `lem_replay_time` hold for each of them, so start `≤ u(m_*+GS)`, event in the span `≤ uS` on average, others 1, `LowQuery` `≤ uS`; the division is computed (`singleT`) | none more |
| lem:replay, "Costs" of a section of an earlier version of the text | `lem_replay_time` (`FTimeLowMain`) | start with the first `Save`: `≤ u(m+(g+g'+2)S+(W+1)(g+1))`; event in the span `u(S+g+g'+(W+1)(g+1)/G+1)` on average, others 1; `LowQuery` is right in `≤ uG(g+1)` | a saved state also has a version of the output behind the last piece; hypothesis on the random numbers = that of `lem_replay` |
| the same with the sizes of the text | `lem_replay_time_sizes` (`FTimeLowSizes`) | start `≤ 3400u(m+GS)`, event `3400uS` on average, `LowQuery` `≤ 13uS` | none more |
| a section of an earlier version of the text, a high query in `Õ(R³)` | `high_query_time` (`FTimeHigh`) | value `T(x,z)`, `≤ QN(2κ+1)+1` steps for `Q` layers with `≤ N` pivots | that the two profiles of each pivot are right is a hypothesis (`PivotSim`); `layer_routes_time` proves it |
| a section of an earlier version of the text, "All outcomes" | `stop_rule`, `event_stopped`, `after_stop`, `query_stopped`, `query_keeps`, `all_outcomes` (`FTimeBounds`) | the sentences on limits and stopping (not those on searches and on the vote); the bounds for every outcome and every policy | about the library's program `rangeLisS`, not about the text's assembled algorithm; the average is over the assignments of each prefix |
| a section of an earlier version of the text, "Space" | `space_any` | for every outcome, after and *during* every operation, also when an epoch changes in the middle of an assignment: `≤ C·n` words | same program; words are bounded by the steps that wrote them; one more epoch is counted than the text needs; "`O(log n)` bits" is `stored_small` of the library, and `text_stored_small` for `textS` |

**The conditions can hold** (`FTimeExamples`): `route_time_conditions` (two sources, `S = 2`, a point at the height of a source, four events, one piece is built again twice), `exRow` (a turned pivot that is also a turned point), `replay_time_conditions` (`S = 16`, `G = 8`, an epoch with 32 events in the span, so four dates of `Save`,
random numbers that are good).
**Mutant**: `mutant_cost`: a route that builds a piece again at each event needs, at *every* event, at least as many steps as the piece has points. With `S²` points no bound `u(S+g+Π_c)` is possible (this last step is not a theorem).

## `thm:below` for the program of the text (`FWhole*.lean`)

| Text | Lean | What is proved | Difference |
|---|---|---|---|
| `thm:below` (a), (b) | `thm_below_program` (`FWhole`) | one counted program `textS K e a a`, `a = ⌈B⌉`, one for all `n`: right with probability `≥ 1-n^(-B)`; for **every** outcome preprocessing and space `D n log^C n`, each query `D n^(4/9) log^C n`, the first `t'` assignments `t'` times this, every `t'` | space = number of steps that wrote the words, as in `thm_below`; "only compares and copies" not stated |
| tie to `text_answers` | third part of `thm_below_program`; `same_answers`, `text_answers_tape` (`FWholeSame`) | the same tape and adversary: with probability `≥ 1-2n^(-B)` `textS` and `Whole.play` of `E*.lean` give the same list of answers, all right | equal answers in the good case, not equal states |
| a section of an earlier version of the text, *Epoch*, *Events*, *Queries* | `epoch_paragraphs` (`FWholeEpoch`) | one epoch, with sums over all outer terms: start `≤ uR⁹ = Õ(n)`, first `m ≤ E` events `≤ m·uR⁴+1`, each query `≤ uR⁴` with the right value | good random numbers are a hypothesis (in `Ctx`) |
| *All outcomes*, "Space" | part (b) of `thm_below_program` | for `textS`, not only for the library's program | as above |
| high rectangle | `highW`, `highW_good` (`FWholeOps`, `FWholeHighGood`) | layers, two routes for each, best offer of all pivots; start `u(m+RH)`, event `uS` on average, query `uS` | the text has `Õ(R³)` for the query: `high_query_time` |
| low rectangle | `lowW`, `lowW_good` (`FWholeOps`, `FWholeLowGood`) | division, both routes, `Save`, log, `LowQuery`; the same three bounds | - |
| "the random numbers are good for the history" | `hist_good`, `since` (`FWholeHist`) | the library's `Good` gives `GoodHist` in both grids, from any start of an epoch | translation of coordinates |

`textS` is built from the counted procedures `twoT`, `twoEv`, `askTwo`, `lowT`, `eventL`, `queryT` of `FTime*.lean`. **From the library, not written again from the text:** the file (`buildS`, `assignS`), the search for the outer terms (`partS`, `incidentS`, `findS`), ranks and layers (`layersS`), the small pieces, the leaves
(`leafTerms`), the epochs and the stopping rule (`epochOps`, `index`, `service`), and the account of the sums (`epoch_good`, `resources`). This section is about the first one, `textS`. **The program `textS` differs from the text:** (1) slots and heights in steps of two, so `2R` for `R` in the division (up to `24R` main pieces,
not `12R`); (2) the outer partition by one patience pass per node of the tree, not by lem:static with binary searches; (3) the points of a leaf from a log of changes, not a search tree;
(4) an event looks at each piece of a route once; (5) the small pieces are the library's, with its differences; (6) three steps for each step of a computation under a limit; (7) a high query is bounded by `uS` here (the text's `Õ(R³)`: `high_query_time`).
Low rectangles are those of the text (`T(x₁,μ) < 256H` at birth); only the proof uses a weaker bound.
The size of the stored numbers: last section of this file.

### The compiled run

`textS` is compiled and compared with brute force. It is a test, not a proof. Three kinds of runs:

* `whole`: `textS` as a service, real constants, words from the tape. For `n ≤ 256` the outer partition is one leaf, so this says nothing about routes. With `K = 0` the limit ends it at once and every answer is 0, as the theorem allows.
* `own`: its epochs (`epochW`) with its own numbers for the routes (`2R`, `R³`, `R⁴`, 256 bins; `R = 2`); only `B, H, P, E` and the number of words are small, so that 8 cells have high rectangles, low rectangles and leaves.
* `small`: the same definitions put together with `S = 4`, `G = 3`, so that `Save` and all rebuilds occur after few events.

In a leaf or a low rectangle the answer has to be the longest chain; in a high rectangle the best chain through a pivot of a layer, because with few words the sample misses pairs (counter "no pivot hits").

**Reads outside of an array.** `Array.getD` compiles to a test and the default value, without the message "index out of bounds" (only `a[i]!` prints it). In the program only `takeT` (`FTimeDefs`) has one: `A[i]?` with `none` as the end of the loop, so nothing is read. Not seen by it: functions of Lean's own library that are not inlined.

Other seeds and settings: 380 events, 14457 queries. Number of steps: on the same events and queries `textS` needs fewer than the library's program (`textrun steps`: events 178M to 225M in one setting, `LowQuery` 79M to 346M in another); nearly all are inside the library's small pieces (one `apply` with 8 cells: 4.3M). **Not run:** the service with its limits on 250 cells or more: `meterS` makes one call for each step, too deep for the stack of a compiled Lean
program (the run of the library's program has the same gap). So limits and routes were never run together. 260 cells without the service (`own` with the real `B = 256`, `H = 64`, `P = 256`, `E = 32`): an epoch starts in about ten minutes with one low rectangle and two leaves; the run was stopped before the first answers.

## The size of the stored numbers (`FSmall*.lean`)

Import `FSmallEvents.lean`.

| Text | Lean | What is proved | Difference |
|---|---|---|---|
| a section of an earlier version of the text, "Space": a number has `O(1)` words | `text_stored_small` (`FSmall`) | `stored_small` of the library for `textS`, with the same hypotheses (`n ≥ 1`, a valid policy) and the same bounds: for every tape and any number of operations, `Small.state B C` with `B = 2^64 (n+2)^5` (all numbers) and `C = 2^9 K (lg n)^e n` (two limits, credit); the array of the values is the present array | only the states between two operations |
| the same | `text_stored_small_events` (`FSmallEvents`) | the same bounds for the whole state after **every prefix of the events** of the next assignment, whatever it is, ends of epochs and stops included; the waiting events are small, too | inside of one event, of one query, or while the file is changed: not covered |
| the same | `small_exponent` (`FSmall`) | for fixed `K`, `e` both bounds are at most `(n+2)^c'` | - |

**What "all numbers" means** is the list `Small` (`FSmallWords.lean`): one definition for each type, by the pattern of its constructor, with a name for each field; a name that is not used is an error. Its docstring names the fields without a condition (values of the array, Booleans, the kind of a term) and says how random numbers, functions, dates and counters are reached. **The proof:** `FSmallKit`, `FSmallMeter` (one profile, version, ticket; the library's `Meter` and `Waves` for `kitW`), `FSmallRoute`,
`FSmallEvent`, `FSmallBirth` (a route, for any `Meter`), `FSmallHigh`, `FSmallLow` (rectangles, with `Save` and the log), `FSmallEpoch` (epoch and frame, for any structures of the outer rectangles), `FSmallClose` (from these conditions to `Small`). File, partition, small pieces and leaves come from the library's theorems. The proofs about pieces, routes and low rectangles are for any kit and any insides of the indices, and `kitW` is put in at the end: with `kitW` inside of the proofs the first version was right
for Lean and nanoda, but con-leche did not finish (stopped by hand at 28 GB). Now nanoda, con-leche and con-ron accept `text_stored_small`, `text_stored_small_events` and `small_exponent` with everything they use (13920 declarations, less than 15 s each, at most 1.1 GB). The two functions of a strip are reached by `Nums.eye`. With four conditions taken out of the list (date of a piece, number of a saved state, slot of a log entry, old version of a ticket) both tests fail, and (2) names exactly these four. **Not
covered**: numbers that exist only inside of one event, of one query (so also the private copy of a saved state in `LowQuery`), or while the file is changed. The lengths of lists and arrays are bounded by part (b) of `thm_below_program` (space in steps, for every outcome). **`Nums.eye`**: a captured number that changes neither a result nor a number of steps is not seen. By reading, only the array `lo` of the first strip of a leg is in no other field; its numbers come from the stored pivots.
