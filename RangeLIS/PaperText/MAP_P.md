# The selector of a layer (`lem:pick`): from the text to Lean (`P*.lean`)

Namespace `RangeLIS.PaperText.Below` (inside: `Pick`). Order: `PSpec`, `PDefs`, `PHalf`, `PMonge`, `PTrees`, `PEntry`, `PLog`, `PRead`, `PGood`, `PLayer`; `PLegs` needs `NSide` and `IText`. `PSize*.lean`: the sizes of the stored numbers.

| Label | Lean theorem | Proved from | Difference to the text | Time part |
|---|---|---|---|---|
| lem:pick | `LayerPick` (contract), **`lem_layer`** (for a history `P 0 … P T`) | nothing assumed; the legs are an input (`PickReads`, `PickChanged`) | explicit `c · lg n ^ e · (κ+1)`, `κ` = one read of a leg; heights in `-n … n` | in the statement: build, every prefix, worst case of a query |
| the structure of its proof | `pickT` (`PDefs.lean`) | library: `Sel.Tree.build`, `Sel.Tree.read`, `Store.Mask.build`, `msort` | the last event of a period is not written into the log, because the selectors are built again directly after it | counted |
| the proof | `pickT_good` | `selGood` (lem:shared), `maskGood` (lem:ends), rows below | none | `build_ok`, `event_ok`, `read_ok` |
| "For neighbouring pivots the difference … does not increase with `z`" | `monge_f`, `monge_b`; `half_low`, `half_high` | `E.ch_monge` (lem:cut-monge) | `μ = z1`; the upper sublist is read with a minus sign on pivots, `x`, `z` | – |
| "`Δ ≤ 2Λ`" | `Half.rise`, `rise_sum` | telescoping | none | `halfT_does`: `O~(1+k+H)` for one tree |
| "the pairs of a start `x` and a pivot whose leg changes form a patch", one sign | `box_f`, `box_b`, `step_big` | `E.ch_box` (lem:event-mask), `E.ch_erase` | none | – |
| "the interval of the pivots that change is found in `Õ(1)` time" | `entryT_does` | `rectsT_does`, `maskGood` | none | `O~(1+k)`, a lookup `O~(1)` |
| "In each of the `O(d)` parts the offers of all pivots have changed by the same number" | `LogOk`, `LogOk.cons` | `step_big`, `Entry` | none | – |
| "A query": cuts, parts, present offers | `cutsT_does`, `partsT_does`, `askLow_does`, `askHigh_does` | `read_wins` | none | `read_ok`: `O~(1+min(D,k))` (`D` is the `d`, `k` the `r` of the text) |
| "If `r ≤ d`, a query reads the offers of all pivots" | `allT_does` | – | none | `O~(1+k)` |
| amortised cost in every prefix | `pick_prefix` | `LayerPick` | constant 3 | `3t(1+k+H/D)` prices |
| "The legs and the intervals come from lem:general (b)" (a section of an earlier version of the text) | `layer_legs`, `pickLayer_of`, `pickPts_of` | `lem_general_b_text` (`MAP_I.md`) | none | the build and the events of the legs are in the statement |
| "Space": "all other stored numbers are slots, heights, scores …" for the selector | `Pick.kept_build`, `Pick.kept_event`, `Pick.Kept.words` | library: `Sel.build_in`, `build_thin`, `Store.cut_in` | explicit bound `2Y+3` | – |
| the same, one layer of a leaf | `row_new_kept`, `row_edit_kept`, `RowKept.words` | `leg_newT`, `leg_changeT` | none | – |
| the same, small pieces with a free `S` | `countsU`, `route_ofU`, `ticket_ofU`, `enoughU` | `namesT_first`, `shift_sizeT`, `apply_sizeT`, `build_smallI`, `edit_agedI` | explicit `(n+2)^37` | – |
| the same, a high rectangle | `highText_sized` | rows above, `divideV_spec`, `event_small` | none | – |

In the statement of `lem_layer` the points `P t`, the legs `s t` and the reports `rep t` of all dates are given. `pickAfter` and `pickRunAt` run the selector on them; they are no programs themselves.
