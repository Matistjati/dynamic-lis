# Empty positions, insertions and deletions for range queries: from the text to Lean (`X*.lean`)

Files: `XGap*.lean` (19), `XGrow*.lean` (12). Namespace `RangeLIS.PaperText.XGap`. For the whole array: `MAP_Y.md`.

Everything counts from 0, except `lem_two_cells`, which has the numbers of the text.

| Text | Lean theorem | File | Difference |
|---|---|---|---|
| paper 2, lem:two-cells | `lem_two_cells` | XGapText | `⊥` is a given integer below all values. The extra symbol is not in Lean. |
| paper 1, lem:gaps | `lem_gaps` | XGapText | A place that gets its old content also counts as one assignment, and an operation at a missing place as none ("at most one"). `Lg` is `⌊log₂(n+2)⌋+1`. |
| the general step, both papers | `lists_right`; its halves `bot_fixed`, `gap_fixed` | XGapMain, XGapCouple | From any structure for fixed requests to one for lists, against an adversary that sees the answers. |
| adversary | `coupled` | XGapCouple | none |
| paper 2, cor:indel-below, every S | `list_trade` | XGapTradeMain | `b` is a given integer. The program uses `⌈B⌉+3` (text: `B+1`) and `4S`. The list lies in the library's array with gaps, not in the program for lem:file. |
| the same for `S = ⌈n^α⌉` | `list_powers` | XGapTradeMain | as above |
| paper 1, cor:indel (a) | `cor_indel` | XGapLine | The period is that of cor:line for the array of `N = slotN n ≤ 12 n` positions, `⌈(N+1)^a⌉`. It is given, and computing it is not counted. Memory is counted in steps, as in the library. |
| the same from thm:main (all updates amortised) | `list_line` | XGapLine | not in the text |
| paper 1, lem:front | `lis_front`, for lists; `Cube.Gap.lis_front` for the array | XGapBot | none |
| paper 1, cor:indel (b), cor:empty | `MAP_Y.md` | | |
| paper 2, cor:growth-below | `grow_trade` | XGrowTrade | Only `S = ⌈n^α⌉`. A build is for `2ℓ` places with `S = ⌈(2ℓ)^α⌉`, given for each `ℓ`. The program uses `⌈2B⌉+3`. Random bits are not counted as memory before a build reads them. |
| paper 1, cor:growth for (a) | `grow_ranges` | XGrowLine | The period is given for each `ℓ`. For (b): `MAP_Y.md`. |
| growth in general | `grow_all` (time, answers), `grow_mem` (memory) | XGrowRight, XGrowMem | |
| sizes of the numbers, paper 2 | `list_sized` | XGapSize | Not in it: numbers that exist only while something is computed, and lengths of lists. Values are inputs and have no bound. |
| sizes of the numbers, paper 1 | `cor_indel_sized` | XGapSizeLine | After at most `(n+2)^c` requests. During an assignment nothing is claimed, only between two assignments. **An unfinished snapshot, which is stored between two operations, is not covered** (as in `SizeMain.lean` for the structure below). |

## Only by reading

* Sizes of the numbers of the growing structures. Between two builds the state is that of the structure for `2ℓ` places (first condition of `memV`), so `list_sized` and `cor_indel_sized` apply to it with `n := 2ℓ`; there is no theorem that says it in one piece.
* The memory during the very first build: at most the number of its steps.
* `memV` counts all steps of a build as memory, besides the old structure. This is more than what is stored.

## Every single insertion

lem:sweeps, cor:single of paper 1: `MAP_SWEEP.md`. Programs that compute the period themselves (`cor_indel_uniform`, `grow_ranges_uniform`): `MAP_UNIFORM.md`.
