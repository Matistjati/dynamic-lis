# One live maximum: from a section of an earlier version of the text to Lean (`J*.lean`)

Files `RangeLIS/PaperText/J*.lean`, namespace `RangeLIS.PaperText.Below`.
The programs are counted (`Steps`); every list operation, reading and writing is paid inside the stores of the library (`Store.Vec`), whose prices are theorems.
"Same program" = the program is by definition (`rfl`, `JState.lean`) the one of the library, and the library's theorem about it is used.

| File | Contents |
|---|---|
| `JSpec` | programs `startT`, `contactT`, `readT`, `inJT`, `columnT`, `intervalT`, `cutT`, `lowestT`, `newContactT`, `slackT`, `slackWT`, `nearestT`, `eightT`, `writeT`, `changeT`; state `LiveT`; invariant `IsT`; contract `LiveGoodT` |
| `JMeet` | `eq:both`, first and second kind, five columns, new contact |
| `JWit` | new slack, new witness |
| `JState` | start, reading, interval `J` |
| `JChange`, `JMain` | one change; **`liveGoodT`** |
| `JLive` | **`lem_liveT`**: `lem:live` in the words of the text, for these programs |
| `JCellSpec`, `JCell` | one input: `CellT`, contract `CellGoodT`, **`cellGoodT`**, `cellAllT` |
| `JSize`, `JWords` | sizes of all stored numbers and of the returned interval |

## Component by component

| Text (a section of an earlier version of the text) | Program | Theorem | Difference |
|---|---|---|---|
| "We keep three stores: `g`, the slack `e` with minima, and a witness `u(s)`" | `LiveT` | `IsT` | none. The library had a fourth store (weights), written and never read |
| "So nothing has to be computed at the start" | `startT` | `liveGoodT`, first part: `P.unit n 0` steps | none |
| "All initial values are computed when they are needed" (`z*`, two columns, least element of `I(s)` by a binary search) | readers in `Base`, from `Sel.Seed` | `Dual.base_good`, `Sel.coldGood` (library) | none |
| ends of `I(s)` "by two binary searches, to the left and to the right of `u(s)`" | `contactT` | `Dual.At.rows` | none; same program |
| rows with `z ∈ I(s)`; "its first and its last row with slack `0`" | `readT` | `Dual.ask_spec` | none; same program |
| `lem:meeting` (a): six comparisons, then the first and the last non-empty row | `Dual.meets` | `Dual.meets_spec` | none. The two rows are read by `lem:ends` (two stores, `MAP_I.md`) |
| `lem:meeting` (b), two cases | `Dual.below`, `Dual.above` | `Dual.below_spec`, `Dual.above_spec` | none |
| `eq:both` | — | `bothT` | none |
| `J` for a decrease: "by `lem:change` with the least and the greatest best rows of the present state" | `intervalT`, `else` | `intervalT_spec` | none; same program (`gains`) |
| `J` for an increase: first zero of `e` in `[r₀,r₁]` or in the interval of (a) with all columns as `W`; a column `y`; both ends of `J` by binary search with the test `z ∈ J` | `intervalT`, `then`; `columnT`; `inJT` | `intervalT_spec` | none; same program. For a patch `y` is the first common column of `I(s)` and the row of the patch |
| `g' := g + τ` on `J` | first store operation in `changeT` | `maxT` | none |
| `eq:newcontact`: "cut into at most five intervals"; "the column nearest to `u(s)`"; "two binary searches give the ends" | `cutT`, `lowestT` (at most five parts), `newContactT` | `lowestT_spec`, `newContactT_spec` | none. The library took the best of nine fixed columns |
| `eq:drops`: two parts outside of `J` as `W`, both cases of (b) with `W = J`; if `J = ∅`, all columns as `W` and nothing else | `slackT` | `slackT_spec` | none. An empty part costs one comparison and two searches and gives the empty interval. The library also looked at two parts for an empty `J` |
| "If there are two, then no row is in both. So the numbers can be added to each interval by itself." | `slackT` | `no_firstT`, `no_secondT` | none. The library united intervals that overlap |
| "and by `-τ` on `[r₀,r₁]` if the weights change" | `slackWT` | `slack_right` | none |
| `u'(s)`: nearest element | `nearestT` | `nearestT_spec` | none |
| `lem:eight`: eight functions; "if `J = ∅`, leave out the first four" | `eightT`, the list in `changeT` | `wit_right` | none |
| "For each `φ` we find the interval by binary search … and write the constant into the store `u`"; "computed for this from the old version of `u`"; "Rows outside … keep their witness" | `writeT` | `writeT_spec` | none. The constant is read as `u'(s)` at the first row of the interval. The library wrote it on all rows that have the value |
| `Change` | `changeT` | `moveT` | none in the steps and their order |
| `lem:live` | `startT`, `readT`, `changeT` | `liveGoodT`, `lem_liveT` | none: `P.unit n κ = c · lg n ^ e · (κ+1)` steps, one fixed `P`, `κ` for one reading. "Every old version can be read and changed again": the version is an argument and stays |
| a section of an earlier version of the text: a live maximum of each input, weights less `ω_i(s∘)` | `cellT`, `CellT.askT`, `weightT`, `matrixT` | `cellGoodT` | when it is made: see `MAP_K.md` |

## Said once: not a gap

* Columns of an interval that belongs to a row are half-open: `(c₀(s), c₁(s)+1)`.
* If the weights change, the text takes `c₁(s) < c₀(s)` behind all columns; here `c₀(s)` is the column behind the last one and `c₁(s)` the last one. The row of the patch is empty in both.
* `slackT` and `writeT` read `I'(s)` again at each test, as the text says ("can be computed"); it is not stored.
* The five parts are made one after the other by the next cut behind the present column; with four cuts there are at most five.
* The initial maxima, slack and witnesses are arguments (`Base`); the record of the library also has a reader of the initial weights, which these programs do not use.

## Tests (`Tests/TextLive.lean`)

Random shapes with up to 7 rows and 10 columns, 12 changes one after the other, both signs, weights and patches; after each change the maxima, both extreme best rows, `J`, all contacts, slack and witness are compared with brute force.
With the program of the text: 1000 instances, no difference (7735 changes, 2498 with `J ≠ ∅`, 3759 patches, 81 patches with `J = ∅` and a new slack, 276 changes in which a witness moves; 4265 proposed patches were not used, because the scores after them do not satisfy `eq:crossing`).
18 wrong variants, each leaves out one step (four cuts, five parts of the slack, eight functions `φ`, four columns in place of five parts). **All 18 are noticed**, some only on rare instances: without the slack behind `J` after 4644 instances, without `φ = c₁(s)` after 4079, and
the one with four columns in two of eight searches with 6000 instances each. The check runs each of them on one instance that is known to be wrong.
Two intervals of the first kind never occurred, two of the second kind in about ten of 45000 changes; so that they are disjoint is shown by the proof only.
