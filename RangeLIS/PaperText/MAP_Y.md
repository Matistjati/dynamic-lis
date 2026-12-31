# Empty positions, insertions and deletions for the whole array: from the text to Lean (`Y*.lean`)

Namespace `RangeLIS.PaperText`.

1. `YGapDefs` (programs for emptied positions), `YGapLis` (`lis_front`), `YGapRun`, `YGap` (the two theorems), `YGapSize` (sizes).
2. `YGapBatch` (operations on several positions with one report), `YGapSim`, `YGapOps`.
3. `YGapListDefs` (lists: the program), `YGapListSim`, `YGapListCost`, `YGapListGrow`, `YGapList` (theorem), `YGapListSize` (sizes; also the states inside an operation, `runS_inside`). The layout is that of `XGapLay.lean`.
4. `YGapSpaceRun`, `YGapSpace`, `YGapSpaceList`, `YGapSpaceSize`: the same for the structure of `RangeLIS/Headline/CubeSpace.lean`.
5. Lists of any length: `YGrowDefs` (program), `YGrowRun` (the run between two builds), `YGrowGood` (`epoch`: a good structure until the next build), `YGrowPr` (`grow_good`), `YGrowConst`, `YGrow`, `YGrowSpace` (memory), `YGrowSpaceMain`.

## Text and Lean

| Text (paper 1, Section 20 of paper 1) | Lean (`RangeLIS.PaperText`) | Remarks |
|---|---|---|
| `lem:front` | `Cube.Gap.lis_front` | also if all positions are empty. `XGap.lis_front` is the same for lists |
| `cor:empty` for Theorem 1.1 of paper 1 | `thm_cube_empty`; sizes: `thm_cube_empty_small` | same `C` as Theorem 1.1 of paper 1 |
| `cor:empty` for `thm:cube-amortised` | `thm_cube_amortised_empty`; sizes: `cube_empty_stored_events` | same `C` |
| `cor:empty` for `thm:space` | `thm_space_empty`; sizes: `space_empty_stored` | power 46, as in `Headline.CubeSpace` |
| "After an insertion or deletion only the last answer counts" | `thm_cube_ops`, `thm_cube_amortised_ops` | `m` positions change, one report: at most `(m+1)` times the bound, every time |
| `cor:indel` b for Theorem 1.1 of paper 1 | `thm_cube_list`; sizes: `thm_cube_list_small` | `C` is 2 larger |
| `cor:indel` b for `thm:space` | `thm_space_list`; sizes: `space_list_stored` | power 48 = 46 + 2 |
| `cor:growth` b for Theorem 1.1 of paper 1 | `thm_cube_grow`; with sizes: `thm_cube_grow_small` | same `C` as `thm_cube_list` |
| `cor:growth` b for `thm:space` | `thm_space_grow`, with memory and sizes | power 48 |
| the general theorem for cor:growth b | `Cube.GrowList.grow_good` | for any structures with `Laws` |

The operations are those of `XGap.Edit`, the list after one is `Edit.after n`: places are numbered from 0, an insertion into a list with `n` places and an operation at a place that does not exist change nothing. Such an operation has a report, too.

"For every `k` the first `k` insertions and deletions" is said as: for every `t' ≤ t`, those among the first `t'` operations (`GapList.movesTo t'`) take at most their number times the bound. Other operations between them are not in the sum.

## The programs, and what is counted

* The new array has `⊥ = -(U+1)` at position 1 for ever, and `⊥` for every empty position. The old programs run unchanged for one position more and `U+1`.
* Making the new array is counted, and for each assignment the change of its arguments and of the report. For a list also the layout, the list of the assignments, and turning a cell number into a position.
* **Difference from the text, harmless**: an operation on a list that changes no cell writes `⊥` into position 1 once more, because the old programs report only after an assignment. The proof of `cor:empty` says that position 1 is never assigned; for `cor:empty` itself this is so in Lean, too.
* `B+1` in place of `B`: `t` operations are at most `t · slotN n` assignments. In `thm_space_list` this is `a+1`.
* `thm_space_empty`, `thm_space_list`: the reports and the memory are those of `cubeSpace` in the sense of `Headline/CubeSpace.lean`: `cubeMemory` bounds it, `Space.Recent` says that nothing older is stored. What is "by reading" there is by reading here. In addition `n+2` (or `slotN n + 2`) cells for the new array are counted.
* **Memory in `thm_space_list`** is bounded before the first and after every operation, with the layout, **and inside every operation** after each of its assignments: that the state there is one of `cubeSpace` is part of the statement, and counted are also all steps of `editG` (the new tree beside the old one, the list of the moves) and two entries for each assignment, for the two lists made of the moves. That a step makes a constant number of words is the cost model.

## Not in Lean, or not claimed

* A bound for a **single** insertion or deletion in the array with gaps. With another array: `cor:single`, `MAP_SWEEP.md`.
* Sizes: numbers that exist only during an operation (the lists of its assignments: cell numbers up to `12 n + 1`, values up to `U + 1`), and what the theorems for the structures below leave out (`MSizeBack.lean`, `CubeSpace/SizeClosed.lean`), lengths of lists and arrays among it.
* Memory for `thm_cube_list`: nothing is said, as for Theorem 1.1 of paper 1.
* The amortised version for lists (`thm:cube-amortised`): not made, since `thm_cube_list` says more.
* `K` depends on `B` (or `a`, `e`) only, and is only proved to exist.

## Lists of any length (cor:growth)

* **Program** (`buildS`, `turnS`, `growS`): as in the text. `ℓ = max(n, m)`, a structure for `2ℓ` places, a build after `⌊ℓ/2⌋+1` insertions and deletions. The operation that builds has its report from the old structure, and the whole build is in its time.
* **One event**: with probability at least `1-n^{-B}` (`1-n^{-e}`) all answers **and** all times (and the memory) hold together, over all builds. As in the text each structure is taken for `2B`: it fails with probability at most `(2n)^{-2B}`, and there are at most `t+1` builds. For `thm:space`: `e' = a+e+1`.
* **Random bits**: one row of `m` bits, read by the builds in turn (`stream`); `m` is any number of at least `(t+1) K log²(n+t)`. The text says only that every build draws new ones.
* **Bounds**: `Mᵢ = max(n, mᵢ)` with the number `mᵢ` of places before the operation. Insertions and deletions: for every `t'` those among the first `t'` operations take at most the sum of their bounds.
* **Memory** (`thm_space_grow`): between the operations, and inside every operation after each of its assignments. For an operation that builds **all steps** of the build are added to the memory of the old structure, so this covers the time when both exist. That a step makes a constant number of words is the cost model. As in `Headline/CubeSpace.lean`, the memory during a single assignment to a cell is by reading.
* `MemLe` hides for which array and which assignments since the last build the structure is in its state ("for some"); `Space.Recent` is about the same ones.
* **Differences from the text, harmless**: `n ≥ 2`. `Q N`, the number of random numbers for `N` places, is given for each `N` (`thm_cube_list` only says that it exists); for `thm:space` it is explicit (`spR`). The row of bits that were not read is not counted as memory.

## Sizes of the stored numbers

The layout: all numbers at most `max (12 n) (U+1)` (`GapList.GapNums`, `runS_nums`), for every outcome. The structure below: the bounds of the old theorems for `n+1` or `slotN n + 1` positions and `U+1`. For `thm_space_*` they hold for every value of the random words and any number of operations.
For `thm_cube_list` the numbers `unpaid` are bounded only on the event of the theorem. For the lists of any length (`thm_cube_grow_small`, `thm_space_grow`) all sizes are stated only on the event of the theorem, and between operations; the counter of the operations until the next build is not in the statements.

## A small run

The generic program of the lists (`GapList.editS`) over a brute-force array, against `Edit.after` and brute force: 1500 operations on lists with 2 to 6 places, no wrong report; 271 operations changed more than one cell, 1102 none, 419 were insertions into a full list. The program `growS` in the same way: 3600 operations, 741 builds after the first, up to
33 places, no wrong report, and every build got the next bits. Planted errors gave wrong reports: emptying is ignored (268 and 262), a build forgets the last place (1694). The structures of the theorems themselves were not compiled for this, and these small runs are not registered checks.
