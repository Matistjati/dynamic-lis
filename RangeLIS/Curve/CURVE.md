# A second proof for the whole curve: table of contents of `RangeLIS/Curve`

**This is not the proof of paper 2.** That is in `RangeLIS/Short/`, and its theorems are the ones to read and to quote (`RangeLIS/Short/SHORT.md`). Here is an older, longer proof of its main theorem, by a longer algorithm. It is only in part independent of the first one: both use the
same theorem for `α > 1/2` (`trade_all`), the same limits, and most of the lemmas in sections 3 to 10 of paper 2, and `RangeLIS/Short/` imports many files of this folder; but they do not share sections 11 to 15. This proof follows a longer text that is not published.
Below, "the paper" and "the text" mean that text, and the labels in the tables and in the comments (`lem:regions`) are labels in it. The list at the end says which of these statements paper 2 has, too.

The theorem: the first `m` assignments in `n^(1+ε) + m n^α` together, each query in `n^(β+ε)`, `β = max {1-2α, (1-α)/2}`; at `α = 1/3` a query in `n^(1/3+ε)`; for fixed `α > 1/3` only powers of the logarithm are lost.
This is about steps that the programs count. Two bounds of paper 2 are proved only in `RangeLIS/Short/`: the one without the term `n^(1+ε)`, and, for `1/3 < α < 7/15`, the one for fewer than `n/S` assignments, `S = n^α`.
**Read first `curve_plain`** (`WEPlain.lean`): the theorem in elementary words.  **`curve`** (`WECurve.lean`) says this for the program `theStep` (`WERoot.lean`), without a hypothesis: `curve_text`, `curve_third`, `curve_cells`, `curve_above`; for lists `AGrowCurve.lean`.
`All.lean` imports every file.  A name `X*` below means all files whose names begin with `X`; a longer beginning wins.
The first lines of each file have `**Paper:**` with the labels of the lemmas and sections of the paper; labels, not numbers.

## From the text to Lean

This is `tab:formal` of the paper, with the file of each theorem; the numbers (1) to (12) are the remarks there.  *Same* means: the same statement, with explicit powers of the logarithm or explicit factors; time and space are what the program counts, and all that the README says under "What is not proved, or only by reading" holds here, too.  AI systems compared the statements, by reading.

<!-- table -->
| text | theorem and file | compared | text | theorem and file | compared |
|---|---|---|---|---|---|
| thm:one-level | `trade_all` PaperText/QWhole | same | thm:two-dates | `thm_two_dates` LTextTwo | weaker (12) |
| lem:cut-monge | `lem_cut_monge` PaperText/CKernelThm | same | lem:flags | `lem_flags` LTextFlags | same |
| lem:transfer | `lem_transfer_a` PaperText/ATransfer, `lem_transfer_b` PaperText/ATransfer, `lem_transfer_c` PaperText/ATransfer | same | lem:term-tests | `lem_term_tests_a` MTextTests, `lem_term_tests_b` MTextTests, `certified_of_test` PCrossTest | in parts (4) |
| lem:winners | `lem_winners` PaperText/AWinners | same | lem:regions | `lem_regions_a` MTextRegions, `lem_regions_b_ratios` MTextRegions, `lem_regions_b` MTextWeights, `lem_regions_c` MTextWeights | same |
| lem:interval | `lem_interval` PaperText/AWinners | same | lem:small-lists | `lem_small_lists_a` MTextRenew, `lem_small_lists_b` MTextListsB | weaker (3), (11) |
| lem:cut-split | `lem_cut_split` PaperText/CStaircases | same | lem:adoptions | `lem_adoptions` MTextAdopt | contract (3) |
| lem:one-point | `lem_one_point` PaperText/COnePoint | same | lem:edges | `lem_edges` MTextAdopt | contract (3) |
| lem:file | `lem_file_T` PaperText/GFile | same | lem:endpoints | `lem_endpoints` MTextEnds, `lem_endpoints_prepare` MTextAdopt | contract (3) |
| lem:event-mask | `lem_event_mask_a` PaperText/EEventMask, `lem_event_mask_b` PaperText/EEventMask, `lem_event_mask_c` PaperText/EEventMask | same | lem:renewal-cost | `lem_renewal_cost` MTextRenew, `lem_renewal_cost_region` MTextRegion | in parts (4) |
| lem:ends | `lem_ends` PaperText/EEnds, `lem_ends_program` PaperText/IEnds | same | lem:dates | `lem_dates` MTextTests, `dates_certified` PCrossDates | contract (3) |
| lem:change | `lem_change` PaperText/EChange | same | lem:group-points | `lem_group_points` MTextDesk | contract (3) |
| lem:shared | `lem_shared` PaperText/ESharedMain | same | lem:frozen | `lem_frozen` MTextDesk | contract (3) |
| lem:cold | `lem_cold` MTextTerms | weaker (10) | tab:desk | `tab_desk` MTextDesk | contract (3) |
| lem:cells | `lem_cells` MTextTerms, `lem_cells_time` MTextTerms | time weaker (8) | lem:group-line | `lem_group_line` OTextLine | contract (3) |
| lem:terms | `lem_terms` MTextTerms | weaker (8) | lem:row | `lem_row` OTextRow | contract (3) |
| lem:dense | `lem_dense` MTextTerms | same | lem:sources | `lem_sources` OTextSources | contract (3) |
| lem:static-scores | `lem_static_scores_text` PaperText/MStaticRead | same | lem:row-screen | `lem_row_screen_a` OTextScreen, `lem_row_screen_b` OTextLegs, `nestScreenGood` QNestGood | contract (3) |
| lem:general | `lem_general_a_full` PaperText/IGeneral, `lem_general_b_text` PaperText/IText | same | cor:row-long | `cor_row_long_a` OTextScreen, `cor_row_long_b` OTextLegs | contract (3) |
| lem:small | `lem_small` PTextTri | by term (1) | lem:artificial | `fam_exact` OFamily | same |
| lem:pick | `lem_pick` PTextPick | same | lem:family | `lem_family_a` OTextFamily, `lem_family_b` OTextFamily | same |
| lem:patch-list | `lem_patch_list_a` LTextLists, `lem_patch_list_b` LTextLists, `lem_patch_list_b_sum` LTextLists, `lem_patch_list_c` LTextApply | same | lem:divider | `lem_divider` OTextDivider | contract (3) |
| lem:product-patch | `lem_product_patch` LTextProduct | same | lem:opening | `lem_opening` OTextOpen | contract (3) |
| lem:signed | `lem_signed` LTextScreens | same | lem:low-life | `lem_low_life_a` OTextLow, `lem_low_life_b` OTextLow, `lem_low_life_periods` OTextLow | in parts (4) |
| lem:history | `lem_history` LTextScreens | same | lem:division | `lem_division` OTextDivision, `lem_division_steps` OTextDivision | same |
| lem:compress | `lem_compress` LTextLong | same | lem:high-step | `lem_high_step` OTextStep | program (5) |
| lem:static-index | `lem_static_index_a` LTextStatic, `lem_static_index_b` LTextStatic | same | lem:low-step | `lem_low_step` OTextStep | program (5) |
| lem:contact | `lem_contact_a` PaperText/EContact, `lem_contact_b` PaperText/EContact, `lem_contact_c` PaperText/EContact, `eq_contact` PaperText/EContact | same | lem:setup | `lem_setup` OTextStep | weaker (5), (6) |
| lem:live | `lem_liveT` PaperText/JLive | same | thm:levels | `holds_all` IInduct, `the_parts` WERoot | weaker (6) |
| lem:joint | `lem_joint` LTextMaxima | weaker (2) | lem:powers | `gaps` EScales, `plan_ok` ERightPar | in parts (4) |
| lem:new-maxima | `lem_new_maxima_a` LTextMaxima, `lem_new_maxima_b` LTextMaxima, `lem_new_maxima_c` LTextMaxima | same | lem:query | `lem_query` OTextQuery | contract (3) |
| lem:renew | `lem_renew` LTextRenew | same | lem:assignments | `lem_assignments` OTextQuery | weaker (6) |
| lem:layer-solvers | `lem_layer_solvers_a` LTextLayer, `lem_layer_solvers_b` LTextLayer, `lem_layer_solvers_c` LTextLayer | (a) weaker (10) | lem:right | `lem_right` OTextQuery, `right_powers` ESides | weaker (7) |
| thm:ordered-maxima | `thm_ordered_maxima` LTextOrdered, `thm_ordered_maxima_solved` LTextSolved | two forms (9) | thm:above-third | `curve_above` WECurve | weaker (6) |
| lem:peak | `lem_peak` LTextTrial | same | thm:main | `curve_text` WECurve | same |
| lem:star | `lem_star` LTextTrial | same | cor:third | `curve_third` WECurve | same |
| lem:potential | `lem_potential_a` LTextTrial, `lem_potential_b` LTextTrial, `lem_potential_c` LTextTrial, `lem_potential_d` LTextTrial | same | lem:two-cells | `lem_two_cells` PaperText/XGapText | same |
| lem:path-order | `lem_path_order` LTextPaths | same | cor:lists | `list_trade` PaperText/XGapTradeMain, `curve_lists` AGrowCurve, `third_lists` AGrowCurve, `above_lists` AGrowCurve | see sec:formal |
| lem:exchange | `lem_exchange` LTextTwo | same | cor:growth | `curve_grow` AGrowCurve | see sec:formal |
<!-- end of table -->

## Letters in the comments

The comments cite the working text with a letter and a number; numbers in brackets, like (31), are its formulas.

| code | in the paper |
|---|---|
| B1–B5 | versions (`sec:versions`); cells (`lem:cells`, `lem:terms`); the sample (`lem:dense`); small triangles (`lem:small`, `lem:small-lists`); inputs (`lem:shared`, `lem:cold`) |
| D1–D6 | the numbers and the contract (`def:contract`); regions and their records (`def:group`, `lem:regions`); `lem:division`; `lem:high-step`; `lem:low-step`; `lem:setup` |
| E1–E5 | epochs and queries (`lem:query`, `lem:assignments`); `lem:pick`; the right line (`lem:right`); the left line (`sec:left`); limits (`sec:limits`) |
| H, H1–H6 | `thm:ordered-maxima`: H the statement; H1 the task (`sec:ordered-task`); H2 halving (`sec:halving`); H3 a trial with a floor (`lem:peak`); H4 how low the floor goes (`lem:star`); H5, H6 `lem:potential` |
| O1–O4 | `lem:artificial`, `lem:family`; `lem:divider`; `lem:opening`; `lem:low-life` |
| P1–P6 | the desk; `lem:group-points`; `lem:group-line`, `lem:frozen`; `lem:row`; `lem:sources`; `lem:row-screen`, `cor:row-long` |
| R1–R5 | `lem:signed`, `lem:history`; `lem:joint`; `lem:new-maxima`; `lem:renew`; `lem:layer-solvers` |
| S1–S5 | `lem:path-order`; `thm:two-dates`; `lem:exchange`; `lem:flags`, `lem:term-tests`; `lem:compress`, `lem:patch-list` |
| T1–T5 | `lem:static-index`; `lem:adoptions`, `lem:edges`; `lem:endpoints`; `lem:regions`; `lem:dates` |

"The text" in a comment is this working text; "paper 2" there is the older construction with `trade_all` (`PaperText/`).

## Files in reading order

### 1. Words, and the lists of changes (paper: `sec:masks`, `sec:lists`)
* `Basic.lean`: orders, increasing differences, masks, ordered lists of boxes, screens.
* `RIndex*`, `RRect*`, `RLine*`, `RSum*`, `RPiece*`: comparison of two functions given by signed rectangles (R1).

### 2. Changing one maximum (paper: `sec:maxima`)
* `RJ*`: the restricted solver of many inputs (R2).  `RRun*`, `RPoint*`, `RStatements.lean`: new maxima from old ones (R3).
* `RSwap*`, `RWitness*`: one optimizer replaced by another (R4).  `RLayer*`, `RL*`, `RB*`: the solvers of a layer (R5).  `R*`: the rest.

### 3. Many inputs at once (paper: `sec:ordered`)
* `H*`: `HBasic`, `HGiven`, `HReads` (what is given), then the trials, the potential, `HMain`, `HMasks` (`high_terms`).

### 4. Comparing two dates (paper: `sec:two-dates`)
* `S*`: ordered paths (`SDefs`, `SPath`), the exchange (`SChain`, `SMain`), the program and its flags (`SProg*`), lists too long for the factors (`STree*`), one raw factor (`SRaw*`), known patches (`SPatch*`).

### 5. The sample, the small triangles, the histories (paper: `sec:sample`, `sec:generations`)
* `D*`: the random sample, right for all rectangles at all dates (`DAll`, `DFile`).
* `B*`: small triangles: ordinary terms (`BOrd*`), high cells (`BHigh*`), the whole (`BTri*`, `BLittle`), as a tool of the step (`BKitDefs`, `BGiven`, `BSame`).
* `T*`: static scores (`TRaw*`), one leg across its adoptions (`TAdopt*`, `TAcross`), from the end of a life (`TEnd*`), regions and any two dates (`TDefs`, `TMain`), quotas (`TQuota`), clock (`TClock`).
* `A*`: the logs of a group and the division of its crossings, as programs of the step (`log_ok`, `cut_ok`).

### 6. Passing a group (paper: `sec:passage`, `sec:sources`)
* `G*`: the desk of one group, points and frozen inputs (`GDesk*`).
* `P*`: lines (`PProg`, `PLine`), rows of groups (`PRow*`, `PGood`), sources inside a group and their trees (`PRole*`, `PSolve`, `PTrace`, `PLayer`), notes (`PWalker`).
* `Q*`: the raw test of a group (`QRaw*`), a row between two dates (`QRow*`), physical sources (`QN*`), `QH*`: the same for a leg of a high cell.

### 7. Low rectangles (paper: `sec:low`, `sec:low-step`)
* `O*`: artificial inputs (`OInput`, `OFamily`), the divider (`ODiv*`), one opening (`OOpen*`, `OTerm*`), the life of a low cell (`OLife*`, `OCross*`, `ORun`), `OLowOk` (`lem:low-step`).

### 8. High layers (paper: `sec:high-step`)
* `PCell*`: the module of one high cell and what is true of it (`PCellGood`), the statements (`PCellStatements`), their sum (`PCellHighMain`, `highOk`).
* `K*`: birth (`KBirth*`, `KGrabSum`, `KGrabCell`), one event (`KPick*`), one adoption (`KAdopt*`), a capture (`KGrab*`), all groups together (`KBill*`); `KFrom*`, `KSm*`: from one cell to its group.
* `TH*`: the edge trees, the closing, what a cell reports.

### 9. One step of the induction (paper: `sec:levels`)
* `I*`: the interface: `ITruth` (the true history), `IKit`, `IClaims`, `IGoals`, `ITerms`, `IStep` (parts of a step), `IInduct` (`holds_all`, `thm:levels`), `INum`, `IStage`, `ITotal`.
* `C*`: the composition: `CTools` (the list of the programs), `CMake`, `CStep` (`compose`), `CContracts`; `CInv*`: a group consists of the lives of its cells.  `CCaptures`, `CAPTURES.md`: what the functions in a state keep.
* `W*`: capture (`WC*`), desk (`WD*`), accounts (`WAccounts`, `WN*`), `WEParts`, and `WERoot` (all parts together), `WECurve` (the final theorem), `WEPlain` (the same in elementary words).
* `Honest*`: every step is in an account.  `UF*`: what no command changes, and the price of the searches.  `US*`: the searches of all terms.  `UFAnswer*`: their answers.
* `TK*`: the test between two dates.  `Door*`: one pair at a kept date.

### 10. The rates and the whole structure (paper: `sec:rates`)
* `E*`: powers of `n` and the plan (`EPow`, `EScales`, `EStatements`), the division (`EDivide`), the selector (`ESel*`), the right line (`ERight*`).
* `IRoot.lean`: the outermost group.  `KAbove*`: only powers of the logarithm above one third (`above_text_of`).  `AGrow*`, `AAbove*`: lists, and lengths that change (`curve_lists`, `above_lists`, `curve_grow`).
* `ETop*`: file, epochs, limits, probability; `ETopDefs` (the program), `ETopStatements`, `ETopMain`.

### 11. The lemmas of the paper word for word (paper: `sec:formal`, `tab:formal`)
* `LText*`: words, lists, maxima, two dates.  `MText*`: cells, regions, generations, the desk.  `PText*`: selector and small triangles.  `PCross*`: from a passed test to a certified pair.
* `OText*`: passages, low rectangles, one step, queries and assignments.  Each file states the lemma as in the text and proves it from the file of its group above.

### 12. The size of the stored numbers (paper: `sec:formal`)
* **`Size.curve_sized`** (`DoorSizeFull`): the stored numbers that it covers have `O(log n)` bits for `t ≤ n^B`, those in the groups only with high probability, for the constants for which the bounds of `CurveText` hold, too.  Its head says what is covered and what is not.
* `DoorSize*`: file and frame on every tape (`DoorSizeFrame`, `DoorSizeWhole`, `DoorSizeText`); logs, base and small cells of a group (`DoorSizeLogs*`, `DoorSizeGroup`, `DoorSizeSmall*`, `DoorSizeVers`); the outermost group (`DoorSizeRoot`, `DoorSizeRun`, `DoorSizeCurve`: `curve_sized_root`); all groups by induction (`DoorSizeKid`, `DoorSizeAll`, `DoorSizeTower`, `DoorSizeRootAll`).
* `KSizeHigh*`: large high cells.  `KSizeLow*`: low crossings and openings.  `KSizeFind*`, `DoorSizeFind*`: searches with their versions.  `DoorSizeIP`: all parts together.

## What one has to read to trust the theorem

**A. The statement** (no proof has to be read; Lean checks them):
* `ETopStatements`: `CurveText`, `CurveThird`, `CurveCells`, and in them `CurveBounds`, `CellBounds`, `Sized`, `Moments`, `wholeText`, `curveText`.  Table in the docstring: phrase of the paper ↔ Lean.
* `EStatements`: `Rates.curve` (the exponent of a query), `Rates.Plan`, `Side`.  For the variants: `KAboveStatements` (`AboveText`), `AGrowStatements` (`CurveLists`, `ThirdLists`, `CurveGrow`).
* From `PaperText`: `EBelowRun` (`E.play`, `E.AllRight`, `E.Op`, `Adversary`, and `E.lisT`, the LIS by brute force), `QSpec` (`Stored`); for empty cells `XGapDefs`.
* From `BelowHalf`: `Service` (`Service`, `Policy`), `OddsTape` (`tapes`); `Headline/Model.lean` (`prob`); `CostModel.lean` (`Steps`).

**B. The hypotheses.**  There are none.

**C. The program, for the time and the space.**  Right answers follow from A alone.  A time is the number that the program returns with its value, so one also has to believe that the program charges for all its work.  The rules are in `COST_MODEL.md`.  They are kept by reading, not by Lean; the checks `curve-charges` and `curve-old` look for mistakes in this:
* the frame: `ETopDefs` (`curveService`, `openT`, `startT`, `pushT`, `readT`, `capsOf`, `stateWords`), `ETopScratch`, `EOuterDefs` (`Door`, `Kind`), and the file (`PaperText/GFileDefs.lean`);
* the induction: `IKit` (`Maker`, `Cmd`), `IGoals` (`Step`), `IInduct` (`rootMaker`, `tower`), `INum` (`Par`, `Num`), `IStage`;
* the step: `WERoot` (`theTools`, `theStep`), `CTools` (`Tools`), `CMake`, `CStep` (`compose`);
* the tools that `theTools` names: the files `*Defs`, `*Prog`, `*Kit*` of groups 1–9.

**D. The size of the numbers** is a theorem of its own, `Size.curve_sized`.  To read: `FrameIn` (`DoorSizeCurve`, with `stateN` in `DoorSizeFrame`), `RootAll`, `TowerIn`, `GroupAll` (`DoorSizeRootAll`, `DoorSizeKid`), `GroupIn` (`DoorSizeRoot`), `allIn` (`DoorSizeIP`) and the predicates that it names.

**E. Not in a statement**: the numbers inside of stored functions, numbers that exist only during an operation, the lengths of lists and arrays in general, and any bound on the numbers for `curve_above`; the time for the rounded powers of `n`, which are given to the program and not computed; that arrays are changed in place and not read in an old state; that a step is a constant number of operations of a word RAM.

Tests against brute force, with planted errors, and witnesses that hypotheses can hold together are in `Tests/Curve`; no theorem depends on them.  `ETopCheck` shows that the final statement is not empty: a program that always answers 0 does not satisfy it (`zero_fails`).

## Statements that paper 2 has, too

The same label, and a common Lean theorem in both tables: `lem:cut-monge` Lemma 3.1, `lem:transfer` Lemma 3.3, `lem:winners` Lemma 3.4, `lem:interval` Lemma 3.5, `lem:cut-split` Lemma 3.6, `lem:one-point` Lemma 3.7, `lem:file` Lemma 4.1, `lem:event-mask` Lemma 5.1, `lem:ends` Lemma 5.2, `lem:change` Lemma 5.3, `lem:shared` Lemma 5.4, `lem:cold` Lemma 5.5, `lem:cells` Lemma 6.1, `lem:terms` Lemma 6.2, `lem:dense` Lemma 6.4, `lem:static-scores` Lemma 7.1, `lem:general` Lemma 7.2, `lem:small` Lemma 8.1, `lem:pick` Lemma 8.2, `lem:patch-list` Lemma 9.1, `lem:product-patch` Lemma 9.2, `lem:signed` Lemma 9.3, `lem:history` Lemma 9.4, `lem:compress` Lemma 9.5, `lem:static-index` Lemma 9.6, `lem:contact` Lemma 10.1, `lem:live` Lemma 10.2, `lem:new-maxima` Lemma 10.3, `lem:renew` Lemma 10.4, `lem:artificial` Lemma 14.1, `lem:family` Lemma 14.2, `lem:two-cells` Lemma 17.1, `cor:lists` Corollary 17.2.
