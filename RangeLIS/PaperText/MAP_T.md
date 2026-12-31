# Leaves of the outer partition: from the text to Lean (`T*.lean`)

Here: a section of an earlier version of the text, "Leaves", and the structure of `lem:one-level`. The quotations are from the draft of a section of an earlier version of the text of 30 December 2026, from which these files were written; there `k` is the `r`, and `D` the `d` of the text of today. All names are in `RangeLIS.PaperText.Below.Trade`. "lib" = program or theorem of the library, used unchanged.
`lem:one-level` itself: `MAP_H.md`, last section.

## The theorem

| Text | Lean | Difference |
|---|---|---|
| "A leaf has at most `S²+E≤2S²` points throughout. Use §3 on this slab and height range, rebuilding after every `S` local events … This gives `Õ(S)` amortised per event and `Õ(√S)` per query." | **`leafText_good : KindGood leafText .leaf`** (`TLeafText.lean`); for any structures of lem:general and any selector: `leafQ_good`, `leafQ_terms` (`TLeafGood.lean`) | the query bound that is proved is `29(√(n/S)+1)` times a power of the logarithm, which is what the contract needs (`sizeA`); the text's `√S` for a leaf (from `m ≤ 2S²`) is sharper when `n > S²`; for one level it is `lem_one_level`. Build `Õ(m+S)`, which `Õ(S²)` covers; the sharper `Õ(m+1)` is `leafText_sharp` (`HSharp.lean`) |

## Sentence by sentence

| Text | Program (`TLeafOps.lean`) | Theorem | Difference |
|---|---|---|---|
| "At its birth use paper 2, Terms, with `P=V=S`" | `nestNew`: lib `partS q.B S S` | `nest_new` (`TLeafNest`), with lib `parts_few`, `partS_cost` | none |
| "In a leaf or low rectangle use paper 2, Short transfers and legs, part (a), for the span with parameter `S`." | `NodeQ.short`, `K.shorts` | `node_new`, `node_edit`, `node_ask`; `Imported.shorts` | the build of a short transfer has a summand `S` in the contract, the text has `Õ(m+1)`. The sum over all terms is still `Õ(m+S)`; without the summand: `nest_sharp` (`HOneBuild.lean`) |
| "A layer consists of all points of one such rank, replaced by the empty layer if there are more than `256m/Λ`." | lib `layersS`; `rowsNew` leaves an empty layer out | `rows_fit`, `full_few` (`TLeafFit`) | none |
| "The list is an antichain because ranks increase strictly along any birth chain." | – | `rows_fit` (from lib's facts on layers) | none |
| "For each nonempty one keep both legs by … part (b), with the least integer `j≥0` such that `Λ≤800·2^j S`." | `rowNew`, lib `climb` | `row_new` (`TLeafRow`) | none |
| "Install [lem:pick] with `H=2Λ` and `D=⌈Λ/S⌉`. The length bound follows from `E≤S`." | `periodQ`, `O.build` | `period_spec`, `len_turn`, `row_new` | `H` is only in the proof. For a leaf the bound comes from "at most `S` events since the build", not from `E` |
| "its event cost is `Õ(S+(k+1)(1+2^j))=Õ(S)`"; "The layer inequality becomes `k=O(S)`" | `rowEdit` | `row_small`: `(k+1)(1+2^j) ≤ 8S` for `m ≤ 2S²`; `node_edit` | none |
| "Its build costs `Õ(m+1)` and its event cost is `Õ(S)` amortised." (selector) | `O.event` | `row_edit`: potential `w = 2·U·S` for each event in the log | none |
| "Its query takes `Õ(1+min(D,k))=Õ(1+√(m/S))` … since Dk ≤ 512m/S" | `O.read` | `reach_small`: `min(D,k)²·S ≤ 800 m`; `leaf_reach` | 800 for 512, since the number of bins may be up to 400 |
| "Return the maximum over the `Q` lists and zero. No offer exceeds the answer, and any pivot on an optimal chain gives equality." | `rowsAsk` | `rows_ask`, `offer_through`, `answer_does`, `node_ask` | none |
| "Only incident events can affect a term." | `nestEdit`: lib `incidentS` | `nest_edit`, `node_off` | none |
| "The term of a query is found in `Õ(1)` time." | `nestAsk`: lib `findS` | `nest_ask` | none |
| "Every use here is covered since `E≤S`." | the random numbers `env.ws` are drawn once | `leaf_cert`: `Good` in `Ctx` gives `Covered`, for at most `S` events in the leaf since its build | the probability itself is in `Q*.lean` and in the library; here it is a consequence of the good event of the run |
| "Initial and subsequent builds cost at most `Õ(S²)` each. They use the actual point list maintained by slot, with no scan of empty slots." | `leafEventQ`: `Shelf.list`, then `nestNew` | `leaf_again_price`, `leafQ_terms` (event) | the tree also holds places that were filled and emptied since the birth of the leaf: at most `m+E ≤ 2S²` of them, and they are paid |
| Space | – | in `trade_all` | `MAP_Q.md` |
| `O(log n)` bits for each number | – | `leafText_sized` (`QNestSize.lean`, `PSizeRow.lean`) | `MAP_Q.md` |
