# The whole program below √n: from the text to Lean (`L*.lean`)

Files: `RangeLIS/PaperText/L*.lean`, namespace `RangeLIS.PaperText.Below.All`. `thm_below_text` was read by an AI system that had not written it (accepted after changes, which are made); the size theorems and `epoch_paragraphs_text` are newer and were not.
Names with "library" are in `RangeLIS.BelowHalf` or `RangeLIS.BelowHalf.Frame`.

## The theorems

| Text | Lean | Difference |
|---|---|---|
| `thm:below` | `thm_below_text (B) (hB : 1 ≤ B) : BelowText textT (TextFile.StoresT …) B` (`LFinal.lean`). `BelowText` (`LAll.lean`) is the statement of `thm_below_program` word by word, with the program as a variable | the program is now `textT`; the statement is that of `thm_below_program`, so what `MAP_F.md` says about it holds here too |
| the same, for any components | `thm_below_all` (`LAll.lean`): any file with `FileGood`, leaves with `LeafGood`, small piece with `SmallGood` (`LSpec.lean`). `thm_below_lib`: its first instance, with the library's components | none |
| *Epoch*, *Events*, *Queries* | `epoch_paragraphs_text` (`LKinds.lean`): `Õ(R⁹)` for an epoch, `m·Õ(R⁴)` for its first `m` events, and a query at the outer term that is found: leaf and low `Õ(R⁴)`, **high `Õ(R³)`** (`askCost`) | the steps of the epoch alone. The steps of the file, and the sum over an assignment, are in `thm_below_text` |
| *Space*, "a step writes `O(1)` words", number of words | `TextFile.StoresT` in `thm_below_text` (`MAP_G.md`) | the words are counted by the steps, as in the text |
| *Space*, "each of them fits into `O(1)` words" | `text_stored_small_all`, `text_stored_small_events_all` (`LSmall.lean`): all numbers of the state at most `2^64 (n+2)^5`, the counters of steps at most `2^9 K lg^e n · n`, also after every single event of an assignment. The list of the numbers is `Num.state` (`LSmallWords.lean`) | the state between events, not the intermediate values of one procedure; the numbers of the tape are in `Env` |

## The program `textT K e a c`

| Text | Lean | Difference |
|---|---|---|
| `lem:file`, "the new slots into the file", then "the events one after the other" | `TextFile.serviceT`, `assignT`, `buildT` (`G*.lean`) | see `MAP_G.md` |
| "the grid, which has its own copy of the slots", "one step for each event" | `Frame.mirror`, `mirS` (library) | none; a section of an earlier version of the text says it |
| a section of an earlier version of the text: `N = 64(n+2)`, `b = ⌈log₂N⌉`, `Q = 8(3B+12)b` numbers with `b` bits, drawn once | `drawS`, `numDraws a c n = 8(2a+c+12)·wordBits n`, with `a = c = B` (library) | none |
| *Epoch*: list the present points through the slots | `renewS`, `pointsS`, `cellsS` (library) | none |
| outer terms with spans, `P = S²`, `V = H` | `partS` in `epochOps`, `Env.std` (library) | see `MAP_H.md` |
| layers of the high rectangles | `layersS` in `highA` (library) | made when the high rectangle is built, not before; the order of independent steps |
| a leaf: a small piece and a search tree | `leafT smallT` (`H*.lean`) | see `MAP_H.md` |
| a high rectangle: two routes for each layer, the second in the turned grid | `highA`, `layerA` (`LOps.lean`); contract `highA_good` (`LHighGood.lean`) | **closed by A**: the division has `R` (`lem:tiling`), where `highW` had `2R`. The slots of the points and pivots are halved at the start, each list paid |
| `eq:high-query`, "without looking at any piece", `Õ(R³)` | `askRows` in `highA.ask`; `highA_query`: at most `60000 u² R³` | **closed by A**: only `Õ(R⁴)` was proved for the program |
| a low rectangle: both routes, `Save`, log, `LowQuery` | `lowA` (`LOps.lean`); contract `lowA_good` (`LLowGood.lean`) | **closed by A**: division with `R`, at most `12R` pieces |
| the small piece (`lem:piece`), live maximum (`lem:live`), legs (`lem:general`) | `smallT = pieceT innerT` (`K*.lean`, `J*.lean`, `I*.lean`) | see `MAP_K.md`, `MAP_J.md`, `MAP_I.md` |
| an event goes to each outer term that it concerns, found on one path | `incidentS`, `editAll` (library) | the terms are read from an array by their numbers |
| "if the epoch has had `E` events: Epoch" | `pushF`, `renewS` (library) | none |
| Query: the outer term of `(l-1, r)`, then read it | `findS`, `epochOps.ask`; `serviceT.ask` | a query with `r < l` returns 0, which the text does not define |
| *All outcomes*: limits `C(n)n`, `C(n)S`, `C(n)Sj` | `startF`, `askF`, `pushF` with `stopS`, `meterS` (library). `C(n) = K lg^e n`. "for every `j` the first `j` events at most `C(n)Sj`" is `credit + U - used` | the limit of the preprocessing has `R⁹` for `n`, and `n ≤ R⁹ ≤ 512n` |
| after a stop: file and copy stay, answers are 0 | `Frame.off` | none; a section of an earlier version of the text says it |
| "To count the steps costs a constant factor" | `goS`, three steps for one | none |

## Not a gap, once

Heights are doubled everywhere, slots only outside of the rectangles (`half` takes them back). Lists for sets. Constants. Two routes of a layer are made one after the other. An epoch's pieces are kept in an array by number.

## The compiled runs

Quick mode: 850 queries with the constants of the theorem, 1,576 with the program's own numbers for the routes, 2,558 with smaller ones, 0 wrong; 16 planted errors in the epochs and 2 in the service, all noticed; no read outside of an array, except `A[i]?` in `takeT`, where `none` is the end of the loop. Occurred (own numbers / smaller ones): events at a layer of a high rectangle
1410 / 537, events in a low rectangle 138 / 137, `Save` 15 / 32, `LowQuery` with a log from a saved state that is not the first 100 / 389, pieces built again in high rectangles 56 / 172, in low ones 16 / 52. Full mode, once: 11 settings of the epochs with 26,090 queries, 0 wrong. With the constants of the theorem and words from the tape, `textT` answered 850 queries on arrays of
at most 20 cells; there the outer partition is one leaf, so these runs test the file, the epochs, the limits and the leaves, but no route. With small numbers for the epochs, on 8 cells, high and low rectangles, `Save`, saved states, pieces built again and new epochs occur, all answers were right and all 18 planted errors were noticed; there the limits are not tested, a pair that
no pivot hits is compared with the best pivot, and nothing is said about growth or probability.

## True by reading only, for `textT`
* Values of the array are only compared and copied: `probeT`, `keyLe`, and the writes of the file.
* The random bits are drawn once, in preprocessing: `startF`, `drawS`. No other procedure gets the tape.
* No array is read again after it was written in place. `Mem.std` (file) and `mirS` (copy of the slots) write the only version; `editAll` writes the array of the outer structures, and after a stop the epoch is dropped (`Frame.off`). Structures with old versions in use are trees that are copied along a path.
* An adversary with coins of its own: by averaging over them. It is in `BelowHalfFor` of the library, but not in `BelowText`.
* One step is a constant number of machine operations. There is no machine program for `textT`; the RAM theorem is about the first program.
