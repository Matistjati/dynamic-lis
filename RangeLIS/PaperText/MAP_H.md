# The partition, the layers, the leaves, and statements that became more precise: from the text to Lean (`H*.lean`)

Files: `RangeLIS/PaperText/H*.lean`. Namespace `RangeLIS.PaperText.Below`; `HSearch.lean` is in `RangeLIS.PaperText.E`, with the definitions of `E*.lean` (`Term`, `Terms`, `span`, `tr`). "Library" is
`RangeLIS.BelowHalf`.

## `lem:terms` (d) (a section of an earlier version of the text)

| Sentence | Lean | Difference |
|---|---|---|
| statement: "If the points are given in the order of their slots, the terms with their spans can be found in Õ(m+1) time" | `lem_terms_d` (`E*.lean`), parts 1-3; program `partS` | none |
| "the term of a given pair … in Õ(1) time" | `lem_terms_d`, part 4; program `findS` | none |
| "all terms that have a given height as a start or as an end … in Õ(1) time" | `lem_terms_d_heights`: the search is `nearS y` (one path, Õ(1) steps, Õ(1) terms); the tests `hasStart y` and `hasEnd y` find exactly these terms of the text, each once | none |
| "if a height is a start or an end of a term, then the interval of its node contains it" | in the proof of `lem_terms_d_heights`, with `BelowHalf.IsPart.near` | none |
| where a section of an earlier version of the text uses it: *Reading* at `z`; *A change of the input* on `[y₁,y₂]` | programs `Piece.ask` / `askT` (`K*.lean`): `nearS z`, then `askOne` tests for the end `z`. `Piece.shift` / `shiftT` (`K*.lean`): `nearS y₁` and `nearS (y₂+1)`, then `shiftOne` tests for the start. `askOne_other`, `shiftOne_other`: any other term of the path costs one step | the tests are made while the terms are used, not before; for the programs of the text the last two lemmas are only by reading, the tests are the same |
| "all terms that an event at a given height concerns … in Õ(1) time" | `lem_terms_d`, part 5 (list of `incidentS`, steps); `lem_terms_d_event`: this list has exactly the terms of the text that the event concerns, each once, with its span, Õ(1) of them | none |
| "an event concerns a term only if its height lies in (x₁,z₂], or in (α,β] for a leaf" | `Concerns`, `concerns_rect`, `concerns_leaf`; `unconcerned`: otherwise no score of the term changes | none |
| "Every node gets the list of its points, in the order of the slots"; "Such passes also give the lists of the two children" | `node_T` (the children get `band X α (μ-1)` and `band X μ β`) | none |
| "for each length ℓ we keep the least slot c_ℓ in which a chain of ℓ of the points that were read can end" | `entry_least` | a chain of points that were read by height is an increasing subsequence of their slots |
| "there are as many of these entries as a longest chain has points" | `entries_len` | none |
| "it is the end of a chain of ℓ points iff ℓ = 1 or c_{ℓ-1} < j" | `new_ends` | none |
| "j replaces the least entry that is greater than j, or it becomes a new last entry" | `entries_new` | none |
| "In a search tree this takes O(log n) time" | `pass_tree` (the tree of the program has exactly these entries; at most `20 lg N` steps) | none |
| "When all points with heights up to z have been read, there are T₀(μ,z) entries" | `ends_count` | none |
| "between the heights of two points this number stays the same" | `ends_same` | none |
| "So one pass gives all intervals of ends" | `ends_T`; program `binsS` (`runs`) | the program closes an interval when the number of entries comes into the next interval of values |
| "For the starts we do the same after a half turn … T₀(x,μ) entries" | `turned_read`, `starts_count`, `starts_T` | none |
| "for each of them we find the span in one pass over the points of the node" | `node_T` (`entriesS`, `m'+2` steps for a rectangle) | none |
| "a node with m' points takes Õ(m'+1) time" | `BelowHalf.crossS_size`, `node_T` | none |
| "everything takes Õ(m+1) time" | `lem_terms_d`, part 1 (`BelowHalf.partS_cost`) | none |
| "The nodes whose intervals contain a given height form a path … we test all these terms" | programs `nearS`, `findS`, `incidentS`; `BelowHalf.IsPart.near`, `near_cost` | the terms of the path are collected in a list, then the list is tested |

## Layers (a section of an earlier version of the text) and their time (a section of an earlier version of the text, *Epoch*)

| Sentence | Lean | Difference |
|---|---|---|
| "for each length ℓ we keep the least height at which a chain of ℓ of the points that were read can end" | `entry_least` for the heights by slots | none |
| "The rank of the next point is one more than the number of entries below its height" | `next_rank`; the pass of the program: `ranks_T` | none |
| "The greatest rank is Λ. Then we sort the points by height, and for each number χ_q one pass over them gives its layer, by increasing heights" | `layers_T`; program `layersS 256 χ` | none |
| "all layers of the rectangle are found in Õ(m_*+1) time" | `layers_T`, last part: `(40 lg N + 5Q)(m_*+1)` steps | none |
| "so all layers take Õ(n) time" | `epoch_layers` | `m` present points; the bound is `(40 lg m + 5Q)·2^22 L³(m+1)` |

## Leaves (a section of an earlier version of the text)

| Sentence | Lean | Difference |
|---|---|---|
| "It gets one small piece without inputs, for the slab of all slots and the heights [α,β]. Its points are also kept in a search tree by slots." | `leafStartT`, `LeafStT` (`pts : Shelf`) | the search tree is a binary tree over all slots, with path copying (`Route.Shelf`, as in the routes) |
| "at most S² points … at most S²+E ≤ 2S² later" | `LeafAtT.few` | none |
| "An event in the leaf changes the tree in Õ(1) time and is prepared … in Õ(S) time. Its ticket is not needed" | `leafEventT`, `leafT_event_price` | none |
| "After every S events in it we build the piece again from this tree, in Õ(S²) time" | `leafEventT`, `leafT_again_price` | the S-th event is not prepared in the old piece, it is only put into the tree; then the piece is built |
| "A query is read as in lem:piece (f), in Õ(S) time" | `leafAskT`, `leafT_prices` | none |
| all together | `leafT_good : PieceGood O V P → TermGood (leafT O) …` | for any small piece `O` |
| *Space* of a section of an earlier version of the text for a leaf | `leaf_newT`, `leaf_pushT`, `leaf_ofT`; `innerSized`, `inner_of` for the piece of the library | for another piece `O`, `PieceSized O` has to be proved |

## Statements that became more precise

New: `lem_piece_life` (`HPieceLife.lean`), `lem_route_text`, `lem_route_text_side`, `source_last` (`HRouteSum.lean`), `allGood_dates`, `allGood_dates_low`, `goodHist_last` (`HDates.lean`).

"same": the Lean theorem of `E*.lean`, `F*.lean` says at least as much as the text. "added": it said less, or did not say it in the words of the text, and the new one is in `H*.lean`. No difference makes the text false.

| Statement | Lean theorem | Result |
|---|---|---|
| **1. lem:piece**: "good at all dates while the piece is in use", also for old versions | `lem_piece_text` (`K*.lean`) asks for good rectangles only at the date, or the two dates, that one operation reads. Its hypothesis is weaker than the one of the text, so it says at least as much | same |
| the lemma as a whole: birth, at most `S` events, every old version | `lem_piece_text` speaks of one operation in a state with a hidden invariant `V`. New: **`lem_piece_life`**, for a list of at most `S` events, good at the dates `0,…,|es|` (birth and last event included). `Made` are all versions that the program can ever make, by (c) and (d) in any order, each one used any number of times; all of them can be read, changed, and take the ticket of the next event. No invariant in the statement | **added** |
| "the values of all ω_i(s) at the birth can be read, then and later" | `AtBirth.read` (`K*.lean`): the readers `I` are fixed at the birth, and every later operation gets the same `I` | same |
| **2. lem:route**: "for every k, the first k events … take Õ(Σ(S+g+Π)) together" | `lem_route_time` has the sum with `S + g + Π_j` for every list of events since the birth, so for every prefix. But only for the small piece of the library. For `textT` there is one event at a time with an account and the bound `S + 28R⁴` (`rowAt_event`), not the sum with `Π`. New: **`lem_route_text`** (`RouteTime`): for the small piece of the text, every `k` written out. **`lem_route_text_side`**: the same for `sideT`, the program with which the routes of the high rectangles of `textT` are born | **added** |
| "all profiles are right after every event" | `lem_route` (`Right`: all cuts and `X`); in `lem_route_text` for the value that is read at `X`, after each `k` | same |
| "built in Õ(m+gS)" | old: `m+(g+1)S`. New in `lem_route_text`: `m+gS` for `g ≥ 1` | **added**; for `g = 0` still `m+S` (then there is at most one source, in slot `X`, and no piece; not used in the proof of the main theorem) |
| "If v_1 = X, the path is empty and the profile at X is 0" | `PathOk` allows it. New: `source_last` | **added** |
| "The event also returns its tickets, with their pieces, and … the interval …, with the sign" | `lem_route_time_event` for the library; new for the text, for the event `k+1`: last part of `lem_route_text`. Of the tickets only the pieces are stated; what a ticket does is `ticketsT_spec` | **added** (text's piece) |
| **3. "date", "in use, both dates included"** in lem:route | `AllGood` asks for the present copies at each date and again directly after the next event, before they are replaced. So the last date is included. New, in these words: **`allGood_dates`** | same; the wording is **added** |
| the same in lem:replay, both routes, pieces replaced by `Route` or by `Save` | `LowData.AllGood`; new: **`allGood_dates_low`** | same; the wording is **added** |
| the same in lem:below-history | `InUse.Ok` asks for **at most** `V` events since the birth, so the date directly after the `V`-th event is included (`V = S`; outer level `V = H ≥ E`). New: `goodHist_last`. The step from here to `AllGood` is `allGood_of_hist` and `low_good` (library) | same; the wording is **added** |
| **4. lem:ends**, first part | `lem_ends` | same |
| lem:ends, last part: values of the four functions in Õ(1) after Õ(q+1); nearest non-empty rows | `lem_ends_program` (`I*.lean`). "there is none" is a number `> n` or `< -n` | same |
| **lem:general** (a) | `lem_general_a_full` (`I*.lean`): build `Õ(m+1)`, event `Õ(S)`, at most `1606 S` products, exact union, reading in every state | same |
| lem:general (b) | `lem_general_b_text` (`I*.lean`): build `Õ(m+1)`, event `Õ(S+(r+1)(1+2^k))`, at most one interval for each leg, reading in every state, pivots fixed | same, if the antichain is listed by increasing heights. `lem:general` does not say this; sec. `masks` does.  |
| **5. lem:shared** | `lem_shared`: only the letter `ζ` for `a`. "all ω_i(s), σ(s,z), l_i and ζ(s) can be read" is now exactly `Reads` | same;  |
| **lem:contact** | `lem_contact_a`, `_b`, `_c`: only the letter | same |

Conventions, no difference: Õ(1) is written out (`soft`, `polylog`, `C·lg^e n`) with a bound `n` for all sizes and coordinates; one step more for the end of a list of events; inputs are numbered from `0`.

## Not a difference (once for all)

Doubled heights `0…2n` in the program; terms have numbers, and their states are in an array; the low rectangle is found from the last low interval on both sides, not from a list of pairs; lists for sets; constants.

## The version with a free number `S`

Files: `HSizes`, `HTiling`, `HTilingMain`, `HOneBuild`, `HOneRun`, `HOneSteps`, `HOneLevel`, `HSharp`. "same" and "added" as above.

| Statement | Lean | Result |
|---|---|---|
| **lem:sizes** (a)-(e) | `Trade.lem_sizes`, for `2 ≤ S ≤ n`, `n³ ≤ S⁷`: all parts, also `E ≤ RS`, `R ≤ S`, and (e) over the real numbers with 16. `Trade.sizes_are`: the program computes these sizes | **added**, same |
| **lem:one-level** | `Trade.lem_one_level`: any slab, any range of heights, `S ≤ M ≤ 2S²`, any number of events. Build `Õ(m+1)`; for every `k` the first `k` events `Õ(kS)`; every pair right in `Õ(√(M/S))`. Good rectangles are asked only for the partition in use at each date, so the hypothesis is a little weaker than that of the text | **added**, same |
| the build `Õ(m+S)` in Lean | It came only from the contract for short transfers. The program was always `Õ(m+1)`: `Trade.nest_sharp`. | **added** |
| the same for the leaves of the whole program | `Trade.lem_one_level_leaf`: the program `leafEventQ`, for at most `S²` events. Its search tree is not made again when the rest is So a list of the present points takes `Õ(S²+E)`, not `Õ(M+1)` as in the proof of the text; the `S` events before pay for it. `lem_one_level` for any number of events is about a variant that also builds this tree again (`oneEventT true`) | **added** |
| **lem:tiling** | `lem_tiling_text`: one theorem with all numbers, `PathOk`, `Π_c`, a single source in slot 0, and the time `60(f+1)²(r+1)(R+r)`, `f = lg(64(n+2))`. Main cuts, walk and path are defined in the words of the text; `pathW_eq`: they are the paths of the program | **added**, same |
| the single source of a low rectangle | has a program of its own, `singleT`. `single_text`: it returns the same path | **added**, same |
| **lem:pick** | `lem_layer`. With `H = 2Λ` it is the lemma: build, every prefix of the events, query, "there is no such `i`", larger intervals are allowed. The legs can be read for `x₁ ≤ x ≤ (p_i)₂` and `(p_i)₂ ≤ z ≤ z₂`, as in the text; lem:general (b) and lem:route supply exactly these ranges. `MAP_P.md` | same |
| **lem:piece** without (f) | `lem_piece_life`; it still has (f), too | same |
| **lem:route**, "read in `Õ(1)` time, also for an earlier state" | `lem_route_text` (`RouteTime`): for every `k` the state after `k` events has readers for all sources. The reader is one fixed program and the state is a value, so later events do not matter. That the arrays of an old state are not overwritten is true by reading only, as a section of an earlier version of the text says | same |
| "each slot in `Õ(1)` of them" | `c₀` is free, a factor of the price | same |
| **eq:pairs** | `All.rowV_birth`, `All.rowV_event` for one route, `All.pairV_birth`, `All.pairV_event` for both routes of a layer: `Õ(m+(k+r+1)S)` and `Õ(S)` with an account, for `rk ≤ 12S`; the program has `k = 12R` | same |
| **eq:high-query** | `Trade.best_pivotV` (some pivot has the value), `Trade.highV_ask` (right, `Õ(√(n/S)+1)`). New: `Trade.highText_sharp`, `Õ(√(n/S))` together with the contract | same |
| **lem:replay**, `Õ(GR) = Õ(R⁴)` | `lem_replay` (right, at most `2g` operations for each entry of the log, fewer than `G` entries), `Trade.lowU_ask` (steps `Õ(GR)`), `GR ≤ R⁴` in `Trade.lem_sizes`. New: `Trade.lowText_sharp` | same |

`leafText_sharp`, `highText_sharp` and `lowText_sharp` say more than the contract `TermGood` of a kind of terms, which has common bounds for all three kinds: the build of a leaf is `Õ(m+1)`, a query in a leaf or a high rectangle `Õ(√(n/S))`, in a low rectangle `Õ(GR)`. Each one is about the states of `TermGood`.
`trade_all` is proved from `TermGood`.
