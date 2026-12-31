# High rectangles for a free number `S`: from the text to Lean (`V*.lean`)

Namespaces: `RangeLIS.PaperText.Below` (`VTree`, `VDivide`, `VOn`), `….Below.All` (`VRow`, `VTwo`, `VLegs`), `….Below.Trade` (the others).

**How to read this.** *Steps*: a theorem about the counted program, right result and number of steps. *By reading*: that a line of a program does what a sentence says; the docstrings and the tables say it, no theorem does.

## 1. The result

| Text | Lean | Difference |
|---|---|---|
| "High rectangles", all of a section of an earlier version of the text | **`highText_good : KindGood highText .high`** (`VHighText.lean`). `highText : TermOps := highV smallT pickT`. For all `a`, `c` there are `K`, `e` such that for every run with `n^3 ≤ S^7`, `S ≤ n`: birth `u (m + S²)`, an event in the span `u S` with the account, other events change nothing, a query `u (R⁴ + √(n/S))` and right | none. The program does not depend on `a`, `c` |
| the same for any small piece and any selector | `highV_good`, `high_part`: hypotheses `PieceGood O V Pr` and `LayerPick P inv R` | none |
| "in `Õ(√(n/S))` time" (a query in a high rectangle) | `highV_ask`: at most `6000 v² (√(n/S) + 1)` steps, without the term `R⁴` | `TermGood` has the weaker form, which the assembly needs |
| it fits with the leaf and the low rectangles | `trade_open leafText_good highText_good` in `QWhole.lean`; no hypothesis is left | none |

## 2. a section of an earlier version of the text, "A cheap division"

| Sentence | Program | Theorem | Difference |
|---|---|---|---|
| "The *main cuts* are `0`, `X` and the multiples of `S²`" | `mainsT` | `mainsT_spec`, `mainsV_ok` | none |
| "We walk down the tree of the main piece that contains the slot `v₁` … Whenever we go to a left child, the right one is a *fine piece* of `v`" | `treeT` | `treeT_spec`, `treeV_ok` | the walk stops one level earlier, when the slot is the left end of the slab, and takes this slab. It is the last right child of the text, so the pieces are the same |
| "The path of `v` goes through its fine pieces, from west to east, and then through all later main pieces. If `v₁` is a main cut, the path has only main pieces" | `pathV` (not a program) and the test `onV` | `pathV_ok` (a path of `lem:route`), `onV_spec` (`f+2` steps) | the path is not a list in the state: an event asks once at each piece whether it is on the path; `Õ(1)` for a source and a piece |
| "We build only those main and fine pieces that some source needs" | `divideV` | `divideV_spec` | none. For the single source in slot 0 all main pieces are needed |
| "A piece that several sources need is built once" | `shareT` | `divideV_spec`: each once | insertion into a sorted list with a search from its start: `Õ(r(R+r))` steps, inside `Õ(m+(R+r)S)` as `r ≤ S`. The text does not say how |
| `lem:tiling`: at most `12R` main pieces, `Õ(r)` fine ones, each slot in `Õ(1)` pieces, a path has `Õ(R)` | | `DividedV` (at most `k + r(f+1)`), `slotV_few` (`f+1` for a slot), `pathV_len` (`k+f+1`); `f = lg(64(n+2))`, `k = 12R` | none |
| `eq:pairs`: `Õ(m+(R+r)S) = Õ(m+S²)` and `Õ(S+R+r+rR) = Õ(S)` | `sideV`, `eventT` | `rowV_birth`, `rowV_event`; both routes: `pairV_birth`, `pairV_event` | none |
| `lem:route` itself | `buildT`, `eventT` for any `Plan` | `buildT_spec`, `eventT_spec` | see `MAP_L.md` |

## 3. a section of an earlier version of the text, "High rectangles" and "The best offer"

| Sentence | Program | Theorem | Difference |
|---|---|---|---|
| "A layer has `r ≤ 256m_*/Λ` pivots. Since `Λ ≥ 256H`, this is at most `n/H`, so `rR ≤ S`" | `layersS` (library) | `Born.width`, `Born.big`, `Born.pivots`, `rowV_high` | the layers are made when the rectangle is built, and `Λ` is counted there |
| "The second legs are the profiles at `X` of a route with the range `[x_1,z_2]` … For the first legs we take the same route in the turned grid" | `pairV`, `twoEvV` | `pairV_birth`, `pairV_event`, `pairV_read`, `RowV.turned` | the two routes are made one after the other |
| "The point of a pivot `p` belongs to the first leg and not to the second … If the point disappears, the vertex `p` stays" | the pivots are never changed | in `legsV_reads` (the legs are the scores of the vertices in the present points) | none |
| "every leg is read in `Õ(1)` time, also in an earlier state" | `legsT`, `legsV` | `legsT_spec`, `legsV_reads` (`PickReads`) | after each event a new array of the pivots with the two roots is made, `3r+3` steps; the selector keeps the one of its last build ("We keep the roots of the legs of that state") |
| "an event returns for each pivot the interval on which its leg changes" | `reportT` | `reportT_changed` (`PickChanged`: exactly the changed arguments, with the sign) | none |
| "the selector of `lem:pick` with the period `d = ⌈Λ/S⌉`" | `layerV`, `eventV`, with `perV` | `layerV_build`, `layerV_event`, `perV_spec`; the selector is `pickT` | see `MAP_P.md` |
| "As `E ≤ H ≤ Λ/256`, the length of the span is always at most `2Λ`" | | `len_span` | none |
| "An event takes `Õ(r+S) = Õ(S)` further time on average" | | `layerV_event`: account `U·2S` for each event since the last build | none |
| "the answer to a query is the best offer of all pivots" (`eq:high-query`) | | `best_pivotV`, `layerV_read`, `highV_ask` | none |
| "a query takes the largest of their best offers, or `0` if there is none" | `bestV` | `bestV_spec` | none |
| `eq:pick-time` | | `min_ask`: `min(d,r) ≤ 23(√(n/S)+1)` | with `n`, not `m_*` |

## 4. Not a gap, once

Heights are doubled, slots only outside of the rectangles (`half` takes them back; each list is paid). Lists for sets. Constants. The number of levels `f` is counted once for each rectangle by `digitsS`.
Main pieces: here at most `12R`, as in the text (the older program has up to `24R`, because its slots are doubled).

## 5. What stands elsewhere

* The sizes of the numbers in `highText`: `highText_sized` (`PSize*.lean`).
* The query bound without `R⁴`, together with the contract: `highText_sharp` (`HSharp.lean`).
* The compiled runs: `README.md`, "Test runs of the whole programs". An outer high rectangle needs `256·S·R² ≤ n` with `R ≥ 2`, so it does not occur below `n = 2^19`; it was run alone, with small numbers in the place of 256.
