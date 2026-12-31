# The file: from a section of an earlier version of the text to Lean (`GFile*.lean`)

Files: `RangeLIS/PaperText/GFile*.lean`. Namespace `RangeLIS.PaperText.Below.TextFile`, because `Below` already has other programs `buildT`, `gatherT`, `renewT`, `spreadT`.

**How it is proved.** `thin F` is the library's file `F` without the lists in its leaves. From `thin F` the program of the text makes the same events as the library's program from `F` and ends in `thin` of the library's new file (`assignT_eq`, `buildT_eq`). So values, order and number of events come from the
library's theorems. The steps are those of the new program: at most 5 times (build: 2 times) the library's.

## The program

| Text (a section of an earlier version of the text) | Lean | Difference |
|---|---|---|
| "`s = 2Lg`, `h ≥ 1` the least integer with `2^h Lg > n`", `X = 2^{h+1} Lg ≤ 12n` | `lem_file_T` (first lines) | none |
| "We store the slots, the array `A`, and for every node its number of elements" | `FileT` | the sizes `s`, `h`, `2^h` are stored, too |
| "A leaf with `k` elements always has them in its first `k` slots …, its other slots are empty"; capacity `C_j` | `Stands`, in `lem_file_T` after any assignments | none; "sorted by key" is `SortedFile` |
| the element with rank `i`, `O(Lg)` | `seatT`; `ranks_T`: at most `Lg + 1` steps | ranks count from 0 |
| the place of a key, binary search over the ranks, `O(Lg²)` | `probeT`, `placeT`; `ranks_T`: at most `3 Lg² + 9 Lg + 6` steps | none |
| *distribute* | `mkLay`, `writeLay` of the library, inside of `spreadT` | the tree is made as a list tree first and then written; linear in the slots |
| build: sort, distribute below the root | `buildT` | the library's `buildS`, then only the numbers are kept |
| *delete* | `takeOutT` | none |
| *insert* | `putInT`, `spreadT`, `gatherT` | none |
| "The slots that a deletion or a new distribution changes are first all emptied and then filled" | `renewT` = `fillT`, `emptyT`, `writeT` | the list of the events is made first, then the slots are written once; so in the array the slots are not empty in between. The states of the text are those of the event list, and the grid carries them out one by one, as a section of an earlier version of the text says |
| "The old element … is deleted before the new one is inserted, and its key changes in between" | `assignT` | none |

## lem:file

| Text | Lean | Difference |
|---|---|---|
| **lem:file** | **`lem_file_T`** | none in the statement; polylogs explicit: build `≤ 200 n Lg`; the first `t` assignments `≤ 1200 Lg² t` steps and `≤ 20 Lg² t` events |
| "a single one needs at most `4X` events" | `lem_file_T` | none; also its time, `≤ 1640 n Lg²` (a section of an earlier version of the text, "Space") |
| "the first `t` assignments rewrite `t·O(Lg²)` slots" | `rewritten_T`: `≤ 6 Lg² t` | none |
| "the number of events is at most twice the number of slots that are rewritten", "at most `s + X` slots" | `moves_T` | none |
| "`O(Lg²)` time for the two searches and the paths, and `O(1)` time for each slot that it rewrites" | `moves_T`: `≤ 22 Lg² + 33 · (rewritten slots)` | none |
| the potential | `Gap.pot` of the library, times `2s`; used in `rewritten_pot` | only inside of proofs |
| "The file has `O(n)` words" (a section of an earlier version of the text) | `file_cells_T`, and `≤ 58 n` in `lem_file_T` | a word for each number, slot and value; 4 for a node |
| (not in the text) no array is read or written outside | `assign_mem`, and in `lem_file_T`: the result and the number of steps are the same on every memory `M` with `M.Ok`; `outside_seen` | `buildT` has no access by number |

## The rest of the section, and a section of an earlier version of the text

| Text | Lean | Difference |
|---|---|---|
| eq:below-answer | `E.eq_below_answer` (`EGrid.lean`, was there) | none |
| eq:route | `E.eq_route` (`EScores.lean`, was there) | none |
| *Turning* | `E.turning`, `E.turn_anti` (`EGrid.lean`, was there) | none |
| the grid has its own copy of the slots, one step for each event | `cellsS` in the library's `startF`, `mirS` in `pushF` | none; the copy is made cell by cell in the build |
| "By lem:file the first `t'` assignments have `Õ(t')` events, and the file itself takes `Õ(t')` time" | `file_phases_T`, `file_cost_T` | none |
| the file in the whole structure | `serviceT I`, for any index `I`; `play_slower`, `below_T` | the constant of the final bounds is 5 times the library's; `K`, `e`, `p` stay |

## Checked in another way

* By the charge checker (only for the modules `GFile*`): 21 programs with `serviceT`, **0 complaints**, self-test passed. No new rule was needed.
* **Only by reading:** no array is read again after it was written in place. In `renewT` both passes over the slots come before the first write; in `assignM` only the new arrays are used after a write.
