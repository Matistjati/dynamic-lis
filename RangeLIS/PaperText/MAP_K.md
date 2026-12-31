# The small piece: from a section of an earlier version of the text to Lean (`K*.lean`)

Form as `MAP_F.md`. All names are in `RangeLIS.PaperText.Below`; files `K*.lean`. "lib" = program or theorem of the library, used unchanged. The program is **`pieceT K`** (`KNameOps.lean`, `KTermOps.lean`), for any structures `K` of `lem:general`;
for the text `K = innerT` (`IText.lean`, with the side of a layer `legsT` of `NSide.lean`). Everything below is proved, without `sorry`.

## The lemma

| Text | Lean | Difference |
|---|---|---|
| lem:piece, all of (a)-(f) with times, versions | **`lem_piece_text`** (`KText.lean`): `PieceTime (pieceT innerT) V c e`; `PieceTime` (`KTime.lean`) writes the statements out. With the library's `innerK`: `lem_piece_timeT` | one constant for all parts; (b) and (f) are `3uS` steps, (a) is `u(m+S)` for the common structures and `u` for each of the `K ≤ S` inputs |
| "Suppose that the values of all ω_i(s) at the birth … can be read in Õ(1) time, then and later, … (eq:inputs) holds" | `AtBirth` (each part with its quotation), `AtBirth.reads` | the price of one reading is a number `κ`; the times have `κ` as a factor of a power |
| "all high rectangles of the piece are good" | hypothesis `pc.Good χ P` at the operations that need it | asked only for the dates that an operation reads, so weaker than in the text |
| "Every old version can be used again …" | `V.name`, `V.geo` speak of values; every operation returns a new value | none |
| the contract that routes, leaves and kits use | **`pieceT_text`**, `pieceT_all`: `PieceGood (pieceT K) V P`; for any live maximum and any `K`: `pieceAnyT` | the contract of the library, word by word |

## Sentence by sentence

| Text | Program | Theorem | Difference |
|---|---|---|---|
| "What a piece stores", for all inputs: partition with `P=V=S`, short transfers, layers, legs with the least `k` with `Λ ≤ 800·2^k S`, selectors | lib `build`, `make`, `climb`, `partS`, `layersS` | lib `geo_of_one`; `H*.lean` (`lem:terms`, layers), `I*.lean` (`lem:general`, `lem:shared`, `lem:ends`) | none; see `MAP_H.md` and `MAP_I.md` |
| "For each term input `i` uses only the starts `s ≥ l_i`. Let `s∘` be the first …; if there is none, the term is ignored" | `termOfT` | `termOfT_does` | none |
| "in a leaf or a low rectangle one [live maximum] … in each layer of a high rectangle two, one behind the other" | `TermVerT`, `makeTermT`, `makeLayerT` | `termGoodT` | none; the live maxima are those of `MAP_J.md` |
| "As weights … `ω_i(s) - ω_i(s∘)`, and we add `ω_i(s∘)` when a value is read" | argument `c` of `makeTermT`; last line of `askOneT` | `TermAtT`, `askOne_someT` | none |
| "We omit pivots below `s∘`, rows above the last pivot, and columns before the first remaining row"; "A layer without pivots offers nothing" | `cellStartT` (`J*.lean`), `none` in `makeLayerT` | `cellAt_makeT` | none |
| "The *version* of an input is a search tree over those terms that have been changed since the birth, … together with a store for `ω_i`" | `NameT`, `nameT` | `NameAtT`, `name_doesT`, `first_treeT` | the tree is over the numbers of all terms, empty places are not stored |
| "If a term is not in the tree, its live maxima are started when we need them. … with the weights and scores at birth" | `termOfT` | `start_when_neededT`, `termOfT_does` | none; the started live maxima are not written back when they are only read |
| "This is right, since in such a term no difference … and no score has changed" | none | `late_start_rightT` | none |
| Reading: "`g_i(z)` is the largest maximum of these terms … the largest value over the layers … the least best row of the term is the least one over the layers that attain the value" | `askT`, `askTermT`, `askLayerT`, lib `bestOf` | `ask_doesT`, `high_askT`, `layer_endsT` | the program looks at all terms of the nodes on one path and tests if `z` is an end |
| (f): "we look for the term of the pair and read the short transfer, or the best offer of all pivots of all layers" | lib `raw` | in `lem_piece_text` | none |
| A change of the input: the terms with `y₁` or `y₂+1`; `τ` on a part of the rows, or `-τ` on the rows above `y₂` | `shiftOneT`, `shiftAllT`, `shiftT` | `shiftOneT_does`, `both_endsT`, `shift_doesT` | none |
| "the interval on which `g_i` changes is found by binary search with (e), in the higher one of the two versions" | lib `gains` in `shiftT` | `shift_doesT` | none |
| Preparation; "The ticket contains both versions of the structures, the list of the changed terms, and the patches" | lib `edit`, `Ticket` | lib `GeoGood`; `MAP_I.md` | none |
| Application: "In each changed term we carry out the change of the live maxima …" | `repairAllT`, `repairT`, `editLayerT` | `repairOne_doesT`, `repairedT`, `editLayerT_does` | none |
| lem:union | – | `lem_union` (F), `gain_ties` (lib), used in `apply_doesT` | none |
| "The gain of a term": the vote, and `O(Q²+1)` | lib `most` | `vote_endsT` (for any `Q` intervals), `vote_rightT`, `high_turnT`; for sets: `votedT_spec` (`KTies.lean`) | none |
| lem:ties | – | `lem_ties`, `lem_ties_interval` (F) | none |
| `Ties(η)` | lib `seekS`, `around` with the test `tieT` | `seek_doesT`; for sets: `tiesT`, `tiesT_eq` | the interval is `[z₁, z₂+1)` in the program |
| "the union of the results is `J` … from the least to the greatest column that was found" | `uniteT` | `uniteT_does`, `apply_doesT`, `ticket_is_J` | none |
| "The time for one input" | `applyC` | `ticket_timeT` (the bound as one formula) | none |
| `O(log n)` bits for each stored number (a section of an earlier version of the text) | – | `pieceT_sizes` (the form of `kitW_sizes`, for any `K` with `InnerSized`), `nameT_of` with the list `nameWords` | for `innerT`: `sizedRoutes` (`LSizeInside.lean`); for `innerK`: `innerK_sized` |

## What was closed, and how

**A**: the program was changed. **B**: the text was changed.

| Difference before | Way |
|---|---|
| live maxima of the library (4 stores, other formulas for contacts) | **A**: `CellT` (`JCell.lean`); all proofs about one input in a term and in a piece are made again over it |
| one side of a layer in the legs | **A**: `legsT` (`NSide.lean`), `innerT` (`IText.lean`) |
| an input gets a state in a term only at the first change | **B**, passage 1 |
| the vote counts for each first and last element | **B**, passage 2 |
| ties are searched only in `J_η` | **B**, passage 3 |
| the partition, layers | **B**, see `MAP_H.md` |
