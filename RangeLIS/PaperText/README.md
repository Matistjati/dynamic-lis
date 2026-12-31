# The numbered statements of the paper in Lean

**Which paper.** Everything on the whole array and on ranges with about √n is paper 1. What is here on ranges below √n belongs to an earlier version of paper 2, with the exponent 4/9, except for `trade_all` and the lemmas that `RangeLIS/Curve/CURVE.md` names with a file of this folder: these are statements of paper 2. The main theorem of paper 2 is in `RangeLIS/Curve/`. The final theorems of paper 1 are proved in `RangeLIS/Headline/` and `RangeLIS/Machine/`. This folder has the **lemmas and theorems of the text, as the text states them**: every numbered lemma, theorem and corollary (86), without the part on the lower bound, which has theorems of its own. For the whole array the formal algorithm is a variant of the one in the text, and reviews had found errors in lemmas that Lean did not cover. So these statements were written from the text, before anybody looked for a matching theorem of the library.
The files `G*` to `N*` are about this newer text. The files `P*` to `Y*`, and some of `H*`, are about two newer parts: below √n there is now a theorem for every `S` between `n^(3/7)` and `n`, with all pairs of exponents on a line (the longer text), and both papers have a section on empty positions, insertions and deletions.

**Names.** `\label{lem:cut-split}` is `lem_cut_split`; a lemma with parts is `lem_…_a`, `lem_…_b` and so on. Displayed equations that carry a proof are `eq_…`. The docstring quotes the sentence of the text and names each difference.

| Files | Sections of the text | Map |
|---|---|---|
| `A*.lean` | ranges: preliminaries, the index, what an edit changes, certificates; the appendices on selectors and static scores | `MAP_A.md` |
| `B*.lean` | ranges: procedures and paths, screening, gains, the cost of the recursion, rebuilding; the theorems for ranges | `MAP_B.md` |
| `C*.lean` | whole array: staircases, the chain of blocks, windows and sampling, probes, local events; the theorems for the whole array | `MAP_C.md` |
| `D*.lean` | whole array: legs, the appendix on strips, work in the background and space | `MAP_D.md` |
| `E*.lean` | below √n: the file, patches, live maxima, the partition, general rectangles; the main theorem | `MAP_E.md` |
| `F*.lean` | below √n: pieces, routes, high rectangles, replay, the random numbers | `MAP_F.md` |
| `GFile*.lean` | below √n: the file with one record for each element | `MAP_G.md` |
| `H*.lean` | below √n: the partition, the search for the terms of an event, layers, leaves; pieces and routes over their whole life; **the lemmas for a free number `S`** (`lem:sizes`, `lem:one-level`, `lem:tiling`) | `MAP_H.md` |
| `I*.lean` | below √n: the structures for all inputs of a small piece (`lem:general`, `lem:ends`), with the legs of the text | `MAP_I.md` |
| `J*.lean` | below √n: one live maximum | `MAP_J.md` |
| `K*.lean` | below √n: the small piece | `MAP_K.md` |
| `L*.lean` | below √n: **the whole program with all components of the text** | `MAP_L.md` |
| `M*.lean` | whole array: static scores, `lem:side`, the build of a copy, **the whole programs with all components of the text**, their sizes | `MAP_M.md` |
| `N*.lean` | whole array: strips and the legs of a layer | `MAP_N.md` |
| `P*.lean` | free `S`: the selector of a layer (`lem:pick`) | `MAP_P.md` |
| `Q*.lean` | free `S`: **the whole program, `thm:below` for every `S`, and `cor:powers`** | `MAP_Q.md` |
| `T*.lean` | free `S`: leaves | `MAP_T.md` |
| `U*.lean`, but not `Uniform*.lean` | free `S`: low rectangles; the sizes of the stored numbers | `MAP_U.md` |
| `V*.lean` | free `S`: high rectangles and their routes | `MAP_V.md` |
| `X*.lean` | ranges: **empty positions, insertions, deletions, lists of any length** | `MAP_X.md` |
| `Y*.lean` | whole array: the same | `MAP_Y.md` |
| `Sweep*.lean` | **every single insertion and deletion** (`lem:sweeps`, `cor:single` of paper 1), for ranges and for the whole array | `MAP_SWEEP.md` |
| `Uniform*.lean` | paper 1: **programs that compute their parameters themselves**; `UniformThe.lean` has the eleven statements on one page | `MAP_UNIFORM.md` |
| `Single*.lean` | paper 1, `cor:single`: programs that compute their parameters themselves; `SingleThe.lean` has the three statements on one page | `MAP_SWEEP.md`, `MAP_UNIFORM.md` |

Each map has one line for each label: the Lean theorem, what it is proved from (a theorem of the library, or new), the difference to the text, and what is proved about the time. `LABELS.md` lists for each number of the paper the
Lean theorems with file and line.

## The algorithms of the text as whole programs

There are three generations. The first one takes some components from the formal programs of the library. In the second one all components do what the text says, with the differences that the docstrings list. The third one is below √n only: the second one with a free number `S`, and with a selector for each layer of a high rectangle.

**Third generation** (`P*` to `V*`):

* **Below √n, every `S`: `trade_all`** (`QWhole.lean`), for the named program `tradeText`. First part (`TradeText`): for all `2 ≤ S ≤ n` with `n³ ≤ S⁷` assignments in `Õ(S)` on average, every query in `Õ((n/S²)⁴ + √(n/S))`, preprocessing and space `Õ(n)`, for every outcome of the random bits, and right answers
  with the stated probability. Second part (`TradePowers`, `cor:powers`): `S = ⌈n^a⌉` for every real `3/7 ≤ a ≤ 1`, with queries in `Õ(n^b)`, `b = max{4-8a, (1-a)/2}`. Third part: `a = 4/9` once more. **The program is given `S`** and does not compute it from `a`. `trade_half`: `a = 1/2`, `b = 1/4`.

**Lists and empty positions** (`X*`, `Y*`): the old programs run on an array with gaps; the program that keeps the places of the list and turns each operation into assignments is new.

* **Ranges**: `XGap.list_trade`, `list_powers` (from `trade_all`; all updates on average), `XGap.cor_indel` (from the structure for √n: every single assignment and every single query, insertions and deletions on average), `XGap.list_line`.
* **Whole array**: `thm_cube_empty`, `thm_space_empty`, `thm_cube_amortised_empty` (a position can be emptied), `thm_cube_list`, `thm_space_list` (insertions and deletions).
* **Every single insertion and deletion**: `Sweep.cor_single` (ranges), `thm_cube_single`, `thm_space_single` (whole array), with a longer array (`Sweep.lem_sweeps`).
* **Lists of any length**: `XGap.grow_trade`, `XGap.grow_ranges`, `thm_cube_grow`, `thm_space_grow`. The structure is built again when the length may have changed by a factor. The number `S`, the period, or the number of random bits is given **for each length**, and random bits that no build has read are not counted as memory.

**Second generation** (`L*`, `M*`):

* **The whole array: `thm_cube_text`** (`MWhole.lean`) is Theorem 1.1 of paper 1, for every single assignment, for the named programs `Whole.cubePreW partsT`, `Whole.cubeAssignW partsT`, `Whole.cubeRunW partsT`; **`thm_cube_amortised_text`** is `thm:cube-amortised`, for `Whole.cubePre partsT` and
  `Whole.cubeRun partsT`. `partsT` is the record of the programs for the scores: the legs `legsT` with the search (A) in every strip, strips and selectors as in the text, and static scores with one link for all sources (`staticT`). The outer half is that of the first generation.
* **Below √n: `thm_below_text`** (`LFinal.lean`) is `thm:below` for the named program `textT`: the file with one record for each element, leaves with a search tree, the small piece `pieceT innerT` with its live maxima and with the legs `legsT`, and high and low rectangles with
  the division of `lem:tiling`. `epoch_paragraphs_text` (`LKinds.lean`): the times of one epoch, and `Õ(R³)` for a query in a high rectangle, for this program.

**First generation:**

* **The whole array: `thm_cube_amortised_program`** (`CPlanThm.lean`). `thm:cube-amortised` for the named programs `cubePre` and `cubeRun`: the text's probes, local and external events, walk, bands, companions and builds, with all trees and
  score structures stored, and with the drawing of the random bits. In one event of the stated probability all reports are right, both time bounds hold, and after every assignment all stored trees, tails and score structures are right (`RepT`; it omits the bands and the intervals `H_p`, which are used only during
  an event).
* **The whole array, every single assignment: `thm_cube_program`** (`DBackCube.lean`). Theorem 1.1 of paper 1 for the named programs `cubePreW`, `cubeAssignW`, `cubeRunW`: the same procedures, and the next copy of each block is built in the background, as in
  the section "Every single assignment" of the text. In one event of the stated probability all reports are right, preprocessing takes `Õ(n)` and **each** assignment `Õ(n^{1/3})` steps, and all present copies, trees and tails are right after every assignment.
* **Below √n: `thm_below_program`** (`FWhole.lean`). `thm:below` for the named program `textS`, whose routes, saved states, logs and low queries are the text's: right with the stated probability, and the times and the space (in steps) for every
  outcome of the random bits. The file, the partition, the layers, the small pieces, the leaves and the rule for stopping are those of the formal program of `BH`.

**Sizes.** Every number that these programs store has `O(log n)` (whole array: `O(log(n+U))`) bits, for every outcome of the random bits. Second generation: `cubeT_stored_small`, `cubeT_stored_bits`, `cubeT_stored_events` (`MSize.lean`, for `thm_cube_amortised_text`), `cubeTW_stored_all`,
`cubeTW_stored_small` (`MSizeBack.lean`, for `thm_cube_text`), `text_stored_small_all`, `text_stored_small_events_all` (`LSmall.lean`, for `textT`). The theorems for the whole array have the hypothesis that the unused cell 0 of the array holds no larger number than the others.
Third generation: `trade_sized`, `tradeText_small` (`QWholeSize.lean`). Lists: `XGap.list_sized`, `XGap.cor_indel_sized` (here an unfinished snapshot, which is stored between two operations, is not covered), `thm_cube_empty_small`, `cube_empty_stored_events`, `thm_cube_list_small`, `space_empty_stored`, `space_list_stored`. For lists of
any length: for the whole array `thm_cube_grow_small` and `thm_space_grow` state the sizes only on the event of the theorem and between two operations; for ranges there is no theorem, and `list_sized`, `cor_indel_sized` hold for the structure between two builds.
First generation: `cube_stored_small`, `cube_stored_bits`, and `cube_stored_events` after each event (`CSmall.lean`, for `cubePre` and `cubeRun`);
`cubeW_stored_small` for the programs with copies in the background (`CSmallBack.lean`): in the event of `thm_cube_program`, together with its reports and times; for every other outcome the same but for one number of the cost model, the steps of a job that are not paid;
`text_stored_small`, and `text_stored_small_events` after each event (`FSmall.lean`, `FSmallEvents.lean`, for `textS`). "Every number" is a list with a condition for each field of each stored type (`CSmallWords.lean`, `CSmallBackWords.lean`, `FSmallWords.lean`).

The docstrings list what differs from the text, and those of the two theorems on the whole array what is not counted. Before them came `thm_cube_a`, `thm_cube_counts` and `text_answers`: the same algorithms without steps, where some values are taken from their definitions.

## What is not proved here

* **Running times of single lemmas, where the formal procedure is different.** Such a time bound counts the steps of the library's program for the same task. `lem:probe`, `lem:true-history` and `thm:block` have only counts of probes, rounds and
  rebuilt pieces in their own theorems; the steps of their procedures are part of `thm_cube_amortised_text`. The product of two permutations is computed by our own program (`product_run`), as the text says; the algorithm from the literature is not formalised.
* **What the work in the background reads** (`thm_cube_text`, `thm_cube_program`). It is paid in parts, so nobody may write to what it reads before it is finished. Lean does not check this, and a run cannot show it, since the model computes the result at the beginning. The other model has read the first program only; the outer half of the second one is the same, and no event of the scores writes
  into an array. The budget of a round is a number that the program is given; its constant comes from an existence theorem. For a smaller budget nothing is claimed.
* **Sizes**: numbers that exist only inside of one event or query, the part of an unfinished copy that a machine has at a moment, and the lengths of lists and arrays for the whole array are by reading.
  A stored function (the cuts of a strip) is compared as a function, so a captured number that changes no result is not seen.
* `lem:route`, `lem:replay` and the high query have their times for the procedures of the text (`FTime*.lean`), from points, pieces and cuts that are given in sorted order.
* "Space" in the theorems is a number of steps that made what is stored. That a step makes O(1) words is by reading. The memory of `cubePre`, `cubeRun` and of the programs with copies in the background is not bounded, in both generations.
* **By reading, for `textT`** (`MAP_L.md`, last section): the random bits are drawn once; no array is read again after it was written in place; one step is a constant number of machine operations. An adversary with coins of its own: by averaging (`thm_below_coins` is about the formal program).
* **By reading, for `tradeText`**: the same as for `textT`; `trade_all` is a theorem about steps, too, and the values are only compared and copied by reading.
* `lem:sweeps` in Lean has other powers of the logarithm for the times, and an assignment to a place writes a whole page; the size of the numbers in this tree is not stated (`MAP_SWEEP.md`). For ranges below √n the program for lists needs an integer below all values that occur; an extra symbol is not in Lean.
* **There is no program for the word RAM for `textT`, for `tradeText`, for lists, and for the programs of `partsT`.** The theorems of `RangeLIS/Machine/` are about the formal programs.
* That the work between two steps is constant is not a theorem.
* "It only compares and copies the values" in `thm:below`; the paragraphs "Space" and "All outcomes" are proved as such for the formal program only (`space_any`, `all_outcomes`).
* That a Lean statement says what the text says cannot be proved. It was compared for all labels by AI systems that had written neither: first they put the Lean statement into words without its comments, then they read the text.

## Test runs of the whole programs

The programs were compiled and compared with brute force. This is a test and proves nothing; it looks for what a proof does not show: a definition that is not the program one has in mind, or a read outside of an array, for which Lean has a
default value and a machine has not. It found such reads in two procedures of `cubePre` and `cubeRun`, and a third was found by reading, in `roundT`, which no run reaches (an empty array was read and the value not used). All three are
repaired; the theorems were true before, too.

**Third generation** (`tradeText` and its parts, compiled). No answer is wrong, and no value from outside of an array is used.

* **`tradeText`**: 5884 queries. With the constants of the theorem on 6 to 16 cells; there the outer partition is one leaf. The epochs with small numbers for bins and scales on 8 to 12 cells, with a query after every event; there all three kinds of terms occur. Three planted errors, each of
  which keeps one kind of term from getting its events, are noticed.
* **Leaves, and the whole program with small numbers**: a leaf alone, with S = 4 to 8 and 34 to 131 points, asked after every event: 804,932 queries; the epochs of the whole program with small numbers for bins and scales, and with the real ones for `(n, S)` near `n^(3/7)`: 111,382; the whole program with all its constants on 9 to 20 cells: 1823. Of 32 planted errors 31 are noticed; the last one (a scale of the legs one step too small) matters only for chains longer than `800 S`, so no small run can show it. These are the numbers of all runs (`all`); the check runs the short ones (`quick`).
* **A low rectangle alone**, with its own sizes and `R = 2`: 71 epochs, 311 events, 5975 pairs, with `n` up to 42, always `G = ⌊S/2⌋`. `Save`, replayed events, changes of the start vector and pieces that are built again occur. All 19 planted errors are noticed; the wrong order in the log only in a copy with `G = 5`. With the real 256 bins no small piece has a high rectangle; these occur in the settings with 2 or 3 bins.
* **A high rectangle alone**, with a number from 6 to 100 in the place of 256 and `R` from 2 to 16. Quick mode: 11,097 queries, and 378,760 with small pieces that read a table; there the errors are planted. Of the 32 planted programs 31 are noticed; the last one (the trees are read with the present legs) is no error. That the selector is never built again costs only time and is seen in the state.
* **Steps** (no registered check): the steps for growing `n` on three lines, next to a mutant that builds a leaf again after every event. It shows that nothing is out of scale, and no exponent.
* **Not tested:** a high rectangle of the outer partition (it needs `n ≥ 2^19`); the programs of the list theorems as wholes. The generic programs for lists ran over a brute-force array (`MAP_X.md`, `MAP_Y.md`).

**Second generation** (`textT`, and `cubePre`, `cubeRun`, `cubePreW`, `cubeAssignW` with `partsT`). The compiled copies are equal to the programs of the theorems by `rfl`; no answer is wrong.

* **`textT`**. With the constants of the theorem and words from the tape: 850 queries on at most 20 cells. There the outer partition is one leaf, so this tests the file, the epochs, the limits and the leaves, but no route. With small numbers for the
  epochs (8 cells) and its own numbers for the routes: 1576 queries; with smaller numbers for the routes, too: 2558. High and low rectangles, `Save`, `LowQuery` from saved states, pieces built again and new epochs occur. All 18 planted errors are noticed. In a high rectangle the
  answer is compared with the best chain through a pivot, since a sample may miss a pair. The long version was run once: 26,090 queries.
* 18 wrong variants are noticed, each on an instance that was found before; the rarest one was found only 2 times in 45,000 random instances.
* **One layer with the legs of the text**: 498 layers, 947 events; 201,779 values and all reported intervals against brute force, also in the old state, and 59,823 static scores. Twelve planted errors are noticed.
* **`cubePre partsT`, `cubeRun partsT`**. With the real constants 120 assignments, n = 27 to 1000; there no layer has a pivot, so strips, legs and static scores do not run. With small ones 305 assignments, where reports, tails, trees and probes are compared
  after every event. 23 planted errors are noticed. Long version, once: 1322 assignments, n up to 4096, and 2893 with small constants.
* **`cubePreW partsT`, `cubeAssignW partsT`**, with a number in place of the budget. 70 assignments with the real constants, 272 with small ones; the new copies are compared, too, before they are taken over. Nine planted errors are noticed, a job that reads the present root
  (`roots`, `now`) by one history made for it only. Long version, once: 670 and 2386.
* **Reads outside of an array**: one, in the library's `K9.sideS`, whose value is not used. The build of the legs has none (`MInside.lean`).
* **Not tested:** the limits of `textT` together with routes; the probability; the growth of the times; the budget of `thm_cube_text`.

**First generation.**

* **`cubePre`, `cubeRun`** (the compiled copies are equal to the programs by `rfl`). With the real constants: 120 assignments, n = 27 to 1000, all reports right, about 1.1 to 1.6 million steps times S for an assignment. There the short windows answer nearly
  everything, because a scale has several windows only for S > 400. So the same procedures also run with small constants in the plan of a copy: 285 assignments, where all reports, tails, searches and stored trees are compared after every event, and layers,
  bands, the walk and rebuilds occur. Eleven planted errors are noticed, six of them only by a tail, a search, a tree or a length and by no report.
* **`cubePreW`, `cubeAssignW`**, with a number in place of the budget, whose constant is not explicit. With the real constants: 70 assignments. With small ones: 272, with budgets for which no job is late, and with small ones for
  which jobs are late. All reports are right. Nine planted errors are noticed. **Two of them only by one history made for them**: a job that reads the present root of the tails in place of the stored one; random runs do not see
  it. That nobody writes to what a job reads is by reading (one of them another model).
* **`textS`**. With its real constants the outer partition is one leaf for n ≤ 256: 850 queries, which say nothing about routes. Its epochs with small parameters (8 cells) and its own numbers for the routes: 1576 queries. A copy with
  smaller numbers for the routes, too, in which twelve planted errors are noticed: 2558 queries. High, turned and low routes, `LowQuery` with logs, `Save` and rebuilds occur; no answer is wrong. In a high rectangle the answer is compared with the best chain through a
  pivot, since a sample may miss a pair.
* Allowed are the program's own questions whether there is such a cell, and two reads in the library, which the runs of `cubePre` and `cubePreW` reach: `K9.sideS`, whose value is not used, and `K8.layerS` behind the last piece (`K8.piecesS`), where the default value, no point, is used and is the right one. It does not see reads inside
  of Lean's own library or Mathlib.
* **Not tested:** the limits of `textS` together with routes (longer runs overflow the stack of the compiled program); the probability; more than about 90 events in one run; the growth of the times.

## Check

    scripts/check_paper.sh        # in the root of the project: builds the folder and checks it
    scripts/kernels.sh paper      # the same theorems in three other kernels

`check_paper.sh` fails if a label of `Checks/paper_labels.txt` has no theorem, if a statement or a definition behind it has changed (`Checks/paper.ref`), and if a theorem uses another axiom than the three standard ones. That the text is still
the one that was compared with Lean is not tested. The programs for the test runs above are not in this project. `scripts/check_curve.sh charges` looks for uncounted work also in `tradeText`.
