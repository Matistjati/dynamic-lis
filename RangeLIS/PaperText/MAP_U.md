# Low rectangles for a free number `S`: from the text to Lean (`U*.lean`)

The quotations are from the draft of 30 December 2026 from which these files were written. Namespace `RangeLIS.PaperText.Below.Trade`. The files use `LSlots … LLowGood` (`MAP_L.md`) and `QSizes`, `QOps`, `QSpec`.

| File | Contents |
|---|---|
| `UKit` | the small pieces for size `S` (`kitU`), sizes of a route, facts at a birth (`Born.ok … Born.two`) |
| `ULow` | the program `lowU`, its rectangle `lowQ`, the invariant `LowU`, one event |
| `ULowGood` | three price inequalities, `lowU_build`, `lowU_edit`, `lowU_keep`, `lowU_ask`, **`lowU_good`** (`TermGood … .low`), `low_part` (the form for `Parts`), `low_lib` |
| `ULowText` | `lowText = lowU (pieceT innerT)`, **`lowText_good`**: nothing generic is left |
| `USizeSpec`, `USizeGoal` | the contract `TermSized` for the numbers stored by one kind of terms, and the statement for the whole program (`GoalSized`) |
| `ULowSize`, `ULowSized` | **`lowText_sized : TermSized lowText lowWords .low 37`** |
| `USizeEpoch`, `USizeFrame`, `USizeMain` | **`goalSized : GoalSized`** |

| Text | Lean | Difference |
|---|---|---|
| "Take `H=SR²`, `G=R³`" | `sizeH`, `sizeG = min(⌊S/2⌋, R³)` | The text has `G ≤ S/2` "for large n"; with the minimum it holds for all `n`. |
| "the separator is `μ=x₂+1=z₁`" | `lowQ`: `μ = en.term.v`, from `Born.ok.cross` | none |
| "Maintain `q(s)=T(s,μ)` … and the forward route from `(0,x₁)` through `O(R)` pieces. Use consecutive pieces by slot of width `S²` in both routes, the first route turned" | `lowT`, `LowData.fwd`, `.bwd`; `lowQ_path` (`≤ 12R` pieces in each route) | The lemma on the division needs `R ≥ 2`; `Born.two` shows it for each rectangle (its node has more than `S²` points). |
| "its build costs `Õ(m+RS)`, and each incident event costs `Õ(S)` amortised" | in `start_sum`, `event_sum` (library) | none |
| "Artificial inputs"; "Use the route's zero state for `x₁`, then send one prefix change through the pieces per drop" | `lem_replay_time` (library, no sizes in it), used through `startT_spec`, `eventL_spec`, `queryT_spec` | none |
| "There are `O(H)` drops since the birth length is less than `512H` and `E≤H`" | `lowQ_max`: `T(x₁,μ) ≤ 513H` | none |
| "At each save first rebuild each forward piece with at least `S/2` events … Between saves `G≤S/2`, hence no forward piece needs a rebuild" | in `eventL`; `lowQ_fits` gives `2G ≤ S` | none |
| "Repeated saves cost `Õ(HR/G)=Õ(S)` per event" | `edit_free`, from `HR ≤ 24 S G` | Constant 24, since `G` can be `⌊S/2⌋` and `R³ ≤ 8S`. |
| "The total initial cost is `Õ(m+S²+RS+HR)`" (one rectangle) | `build_free`: `u (m + S²)`, from `R³ ≤ 8S`, `HR ≤ 8S²` | none |
| "a query costs `Õ(GR)=Õ(R⁴)`" | `lowU_ask`: `u G R`; `lowU_good`: `u (R⁴ + √(n/S))` | none |
| "All operations on versions are on actual point sets, … so no additional hitting event is needed" | `lowQ_all`, from the good random numbers of the run (`sinceP`) | none |

`u = 20000000 (K lg^e n)²`; the constant of `L*.lean` for `S = R⁴` is 3000000. `R` and `G` are computed at each birth in one step (a constant number of operations with numbers); an event reads `G` from the state.
Slots are counted in steps of one inside a rectangle, as in `lowA`; the halving of the list is paid. **So `12R` pieces is the right number here**, and it is a theorem (`xP_free`: `X = |f| ≤ 12n`; `lowQ_path`). The library's own coordinates are doubled (`wide f = 2|f| ≤ 24n`); a division of these would have up to `24R` pieces. The program divides `(0, X]`, not `(0, wide f]`.
The age of a piece (below `S/2` at a save, at most `⌊S/2⌋` events later, so at most `S-1`) is in the library's `eventL_spec`; what it needs from the sizes is `2G ≤ S` (`Sized.G_half`).

## The sizes of the stored numbers ("Space" of a section of an earlier version of the text), for free `S`

| Text | Lean | Difference |
|---|---|---|
| "All other stored numbers are slots, heights, scores, differences of scores, and sums of polynomially many numbers `±1`.  So each of them fits into `O(1)` words" | `goalSized` with `lowText_sized`, `highText_sized` (`PSize*.lean`), `leafText_sized` (`QLeafText.lean`) | Every stored number is at most `(n+2)^b`; `b = 37` for each kind of terms. The limits and the credit are at most `2^9 K lg^e n · n`. |
| on every tape, after any number of operations | `StoredSmall` | none |
| between two events of one assignment | `StoredSmallEvents` | none |

Trusted: that the lists (`stateQ`, `lowWords`, …) name all numbers of a state. **Not covered**: numbers that exist only during one event or one query, and the lengths of lists and arrays.
The proofs for `Save`, the log and the start are those of the library (`FSmallLow.lean`) with `DataU` in the place of `DataS`; those for the epoch, the frame and the runs follow `SizeEpoch.lean` and `LSmallEpoch.lean`, with the present points added.
