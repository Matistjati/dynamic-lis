# Paper 2 and Lean: every numbered statement

The theorems of paper 2 are in this folder (`Short/`); what it shares with paper 1 and with the second proof is in `RangeLIS/PaperText` and `RangeLIS/Curve`. **Read first `the_plain_uniform`** (`ShortUniformThe.lean`, with `PlainUniform` in `ShortUniformMore.lean`): the main theorem in elementary words.
To quote: `the_curve_uniform`, `the_third_uniform`, `one_level`, `the_below_uniform`, `the_above_uniform`, `the_lists_uniform`, `the_third_lists_uniform`, `the_above_lists_uniform`, `the_grow_uniform`; about the size of numbers `the_sized_uniform`; all in the namespace `RangeLIS.Short`.

**These theorems are about steps that the programs count, and whether a program counts all its work is not in them.** `cheat_curve_uniform` in `Tests/Short/UniCheat.lean` proves the statement of `the_curve_uniform` for a program that computes every answer by brute force and does not count this. So the theorems say something about time only
together with the text of the program. `scripts/check_short.sh charges` looks for uncounted work; the program begins in `ThePieces.lean` (`thePieces`) and, for `α > 1/2`, in `RangeLIS/PaperText/QSpec.lean` (`tradeText`).

The table was made by reading, by an AI system (quantifiers, order of the constants, borders, ties, empty cases, what is counted). A second one made a list of its own first, for all of sections 11 to 17 and for 15 labels of sections 3 to 10, and then compared; the differences are in the rows. *Same* means: the same statement, up to explicit factors.
In the table and the remarks, "the longer text" is an unpublished text with another proof of the main theorem (`RangeLIS/Curve/CURVE.md`). Comments in the files say "paper 2" for the structure of Theorem 1.3 (`tradeText`, `trade_all`).

A name is written Folder/File:name. "Contract" means: a definition that says what a program must do; the theorem says that the program does it. The words of the contracts are in the row `contract`.

In all statements about programs, the numbers of rows and columns are at most `n` (or enter through a logarithm), and "ordered" lists are given in this order.

**Status.** Every Lean theorem in the table is proved; where it says less than the text, the row says so. `thePieces` (`ThePieces.lean`) is one closed program, `thePieces_ok` says that each part keeps its contract, and the theorems named `the_…` are about this program and assume nothing. Which axioms each theorem uses: `Checks/Short/short.ref` (made by Lean).

## Statements

<!-- table -->
| label | no. | Lean | compared | what is different |
|---|---|---|---|---|
| thm:main | 1.1 | Short/ThePieces:the_curve, Short/PlanCurve:CurveShort, Short/TheMore:the_plain, Short/ShortMoreCells:short_plain, Curve/ETopStatements:CurveBounds, Short/ShortSharp:SharpBounds, Short/ShortFramePrompt:Prompt | same | the first `t` assignments take `D t n^α`, for every tape and every `t`, as in the text (8). `α = 1` is allowed; at most `D log⁶ n` bits. That values are only compared and copied is not in the statement (1). Sizes of numbers: row `sizes`. For `α > 1/2` the program is the one of thm:one-level (`tradeText`), with `S` a little below `n^α`, not `thePieces`; for small `n` it is brute force |
| cor:third | 1.2 | Short/TheMore:the_third, Short/ShortMore:ThirdShort | same | the same: `D t n^(1/3)` |
| thm:one-level | 1.3 | Short/ShortMore:one_level, Short/ShortMore:OneLevel, PaperText/QSpec:Trade.Bounds | same | no term `n` in the time of the assignments, as in the text |
| lem:cut-monge | 3.1 | PaperText/CKernelThm:lem_cut_monge | same | |
| def:transfer | 3.2 | PaperText/ATransfer:lem_transfer_a | same | the definition is `transfer` there; `tr` and `score` for points |
| lem:transfer | 3.3 | PaperText/ATransfer:lem_transfer_a, PaperText/ATransfer:lem_transfer_b, PaperText/ATransfer:lem_transfer_c | same | |
| lem:winners | 3.4 | PaperText/AWinners:lem_winners | same | |
| lem:interval | 3.5 | PaperText/AWinners:lem_interval | same | |
| lem:cut-split | 3.6 | PaperText/CStaircases:lem_cut_split | same | |
| lem:one-point | 3.7 | PaperText/COnePoint:lem_one_point | same | |
| lem:file | 4.1 | PaperText/GFile:lem_file_T | same | |
| lem:event-mask | 5.1 | PaperText/EEventMask:lem_event_mask_a, PaperText/EEventMask:lem_event_mask_b, PaperText/EEventMask:lem_event_mask_c | same | |
| lem:ends | 5.2 | PaperText/EEnds:lem_ends, PaperText/IEnds:lem_ends_program | same | |
| lem:change | 5.3 | PaperText/EChange:lem_change | same | |
| lem:shared | 5.4 | PaperText/ESharedMain:lem_shared | same | |
| lem:cold | 5.5 | Curve/MTextTerms:lem_cold | weaker | Lean also assumes that no pivot is lower than the first site. `lem_cold_desk` does not use it |
| lem:cells | 6.1 | Curve/MTextTerms:lem_cells, Curve/MTextTerms:lem_cells_time, Short/CellsCost:cells_ok | time weaker (2) | the time only if `M` divides `V` |
| lem:terms | 6.2 | Curve/MTextTerms:lem_terms | weaker (2) | `M` divides `V`, the same `V` in the whole tree |
| def:dense | 6.3 | Short/ClaimsGood:Dense | same | "at most `ηQ` layers miss", written `L³ · missing ≤ Q`; also for a layer without pivots |
| lem:dense | 6.4 | Curve/MTextTerms:lem_dense | same | |
| lem:static-scores | 7.1 | PaperText/MStaticRead:lem_static_scores_text | same | |
| lem:general | 7.2 | PaperText/IGeneral:lem_general_a_full, PaperText/IText:lem_general_b_text | same | |
| lem:small | 8.1 | Curve/PTextTri:lem_small, Short/LeafMain:leaf_ok | by term | `lem_small`: the time of an event for each term alone. `leaf_ok` has the sum over all terms, for leaf units (at most `S²` points at birth), and says "helper" in place of "products" |
| lem:pick | 8.2 | Curve/PTextPick:lem_pick | same | |
| lem:patch-list | 9.1 | Curve/LTextLists:lem_patch_list_a, Curve/LTextLists:lem_patch_list_b, Curve/LTextLists:lem_patch_list_b_sum, Curve/LTextApply:lem_patch_list_c | same | (c): at most `n` patches and at most `n` boxes in a list (10) |
| lem:product-patch | 9.2 | Curve/LTextProduct:lem_product_patch | same | |
| lem:signed | 9.3 | Curve/LTextScreens:lem_signed | same | |
| lem:history | 9.4 | Curve/LTextScreens:lem_history | same | |
| lem:compress | 9.5 | Curve/LTextLong:lem_compress | same | the text now says that the pairs are the same and that at most `k` boxes are flagged, as Lean does |
| lem:static-index | 9.6 | Curve/LTextStatic:lem_static_index_a, Short/LegRectsMain:lem_static_index_b | same | part (b) is new text: `≤ 2m` rectangles, readable values, also `0` for `z < h_i`. Two vertices may have the same slot |
| lem:contact | 10.1 | PaperText/EContact:lem_contact_a, PaperText/EContact:lem_contact_b, PaperText/EContact:lem_contact_c, PaperText/EContact:eq_contact | same | |
| lem:live | 10.2 | PaperText/JLive:lem_liveT | same | |
| lem:new-maxima | 10.3 | Curve/LTextMaxima:lem_new_maxima_a, Curve/LTextMaxima:lem_new_maxima_b | same | new text only because part (c) of the longer text is left out |
| lem:renew | 10.4 | Curve/LTextRenew:lem_renew | same | new text, repaired in the evening: `σ` and `σ'` are both read during the renewal |
| lem:steep | 11.1 | Short/Steep:steep_a_order, Short/Steep:steep_a_patch, Short/Steep:steep_a_path, Short/Steep:steep_b, Short/Steep:steep_c | same | for every `Ω` larger than the range, not only `8(n+2)²` |
| lem:hull | 11.2 | Short/Hull:lem_hull | same | |
| lem:refusal | 11.3 | Short/Hull:lem_refusal | stronger | that `Δg` is equal at both corners is not used |
| lem:old-row | 11.4 | Short/OldRowMain:lem_old_row, Short/OldRowText:old_row, Short/OldRowText:Asked | same | Lean: `ℓ, Θ` and the number of rows are at most `n` (10). `old_row` has the exact number of steps |
| lem:along | 11.5 | Short/AlongText:lem_along, Short/AlongPoints:Listed, Short/AlongRuns:Spans, Short/HullCount:Change | same | Lean: `ℓ, k, P ≤ n` (10). Stronger: `≲ k + P` flags instead of `P`; `≤ ℓ + 2k` runs exactly |
| lem:one-column | 11.6 | Short/AlongOneColumn:lem_one_column, Short/AlongOneColumn:lem_one_column_legs | same | Lean: `log ℓ ≲ 1` (10), at most `n + 1` pivots, heights in a range of length `≤ n`. Only the changed first legs must be ordered |
| def:calculation | 12.1 | Short/ClaimsCalcDefs:Calc.Ok, Short/ClaimsCalcDefs:CalcData | same | at least one name reaches the last cut; the text leaves out calculations without names |
| lem:contacts | 12.2 | Short/ContactsHit:lem_contacts, Short/Contacts:EdgeLow, Short/Contacts:EdgeHigh, Short/ContactsDefs:Layer.Ok | same | "every term" is every term that meets `[x₋,x₊]`, as fixed before the lemma; layers without pivots are left out on both sides |
| lem:charge | 12.3 | Short/ContactsCharge:lem_charge, Short/ContactsPatch:path_charge, Short/ContactsPatch:product_charge, Short/GroupCharge:charge_sum | same | explicit: `≤ ek + 2cDm` for `m ≤ 3k` patches, `e` terms for an event, `c` for a node, `D` depths |
| lem:group-points | 12.4 | Short/GroupPointsClaim:points_claim, Short/ContactsPoints:lem_group_points | contract (3), as rates (4) | "three quarters of the layers can be used" is a hypothesis; the caller has it from `most_ok` and `lost_mid` (`CalcWay.lean`). Lists of at most `n²` pairs, `2⁶⁴ ≤ n` |
| lem:group-boxes | 12.5 | Short/GroupBoxText:boxes_claim, Short/VoteLemma:lem_group_boxes, Short/VoteSharp:vote_sharp | contract (3), as rates (4) | the same; `lem_group_boxes` counts the refused boxes with explicit factors |
| lem:group-intervals | 12.6 | Short/GroupIntClaim:intervals_claim | contract (3), as rates (4) | the same; `≤ ℓ + 6k` runs exactly |
| lem:cold-desk | 12.7 | Short/ColdText:lem_cold_desk, Short/ColdText:SpanOk, Short/ColdDefs:Profiles, Short/ColdDefs:LayerDesk.Good | same | the list of the sites that are kept as rows is given |
| thm:calc | 13.1 | Short/CalcDone:calc_done, Short/CalcMain:CalcClaim | **as rates** (4) | not the sums `Σ C_c`, `Σ P_c`, but: if every helper has `C_c ≤ c_φ k_c` and the price `c_ρ k_c`, then `C ≲ (t + c_φ) k`, `P ≲ (t (t + c_φ) + c_ρ) k`. `t ≤ n`, at most `n` names |
| lem:recurrence | 13.2 | Short/RecurMain:lem_recurrence, Short/RecurMain:lem_recurrence_steps, Short/RecurMain:Step, Short/RecurMain:Help.Fits, Short/ClaimsCalc:calc_fits | same, not used | the sums of thm:calc are its hypothesis `Step`, which no theorem supplies: `At` has one rate for all helpers, and from common rates the sums do not follow (9). The main theorem uses `calc_fits` |
| lem:fixed | 13.3 | Short/FixedText:fixed_ok, Short/ClaimsParts:FixedOk, Short/ClaimsUnits:FixedLegClaims, Short/ClaimsUnits:FixedTransClaims | weaker (5) | only under eq:sizes and for `p ≤ S/(2g)` sources. Stronger: it can also be finished |
| lem:artificial | 14.1 | Curve/OFamily:fam_exact | same | |
| lem:family | 14.2 | Curve/OTextFamily:lem_family_a, Curve/OTextFamily:lem_family_b | same | |
| lem:inputs | 14.3 | Short/InputsText:inputs_ok | same | the price is paid once, before the list is read |
| lem:sweep | 14.4 | Short/SweepRun:lem_sweep, Short/SweepKit:lowKit_ok, Short/ClaimsDesk:LowKit.Ok | weaker by 1 | at most `2V' + 1` signed rectangles; the text has `2V'` |
| lem:units | 15.1 | Short/PlanCaps:cap_step, Short/PlanCaps:cap_zero, Short/ClaimsGood:Cap, Short/UnitPaper:cross_sizes, Short/ClaimsUnits:GroupClaims, Short/ClaimsUnits:CrossClaims | in parts (6) | (a) with a weaker bound for the levels above the last one; (b) is not a statement of its own |
| lem:suspend | 15.2 | Short/UnitPaper:lem_suspend, Short/UnitMain:group_ok, Short/TheTime:the_suspend | in parts (6) | `lem_suspend`: the builds in one group; the steps of the program are in `group_ok`. `the_suspend`: for the units of the written program, without a hypothesis about the prices of births |
| lem:prices | 15.3 | Short/PlanInduct:tower_ok, Short/LegDone:leg_ok, Short/LowDone:low_ok', Short/CrossMain:cross_done, Short/LeafMain:leaf_ok, Short/BottomMain:bottom_ok, Short/ClaimsUnits:ViewClaims, Short/ClaimsUnits:SideClaims | same, contract | flags `K g k`, price `K² g² k`; `K²` is again a number `K` |
| lem:advance | 15.4 | Short/AdvanceMain:legKitOf_ok, Short/AdvanceKit:legKitG_ok, Short/ClaimsDesk:LegKit.Ok, Short/ClaimsDesk:layerSum | same | eq:advance was repaired: the sum over the layers of marked terms is `layerSum` (`1 + W` summed up, with one `1` for each term). `≲ S k` is not in `LegKit.Ok`, but in `LegClaims.run` (proved by `leg_ok`), for all events of a life together |
| lem:structure-time | 15.5 | Short/TimeEpoch:structure_time, Short/TimeEpoch:desk_of_last_save, Short/TheTime:the_structure_time, Short/TheTime:the_outer | in parts | the time, with epochs of `S⌈n/S²⌉` events (7); `the_outer` has it for the steps of the whole program (`Outer.Good.events`), `the_structure_time` for the units. "Every calculation has the desk of the last save" is not a theorem: the desk is in `LegKit.Ok`, and `desk_of_last_save` says only that no event lies between the last save of a unit and that of its group |
| lem:query | 16.1 | Short/QueryMain:query_ok, Short/ClaimsTop:QueryOk, Short/ClaimsRoot:askN | same, contract | the program counts `ℓ_*` events in the whole grid, the text for each rectangle |
| lem:assignments | 16.2 | Short/PlanRoot:root_ok, Short/ClaimsParts:RootOk, Short/ClaimsRoot:Outer.Good, Short/TheTime:the_outer | in parts | time of one epoch without a term `n`, as in the text. The space is only in `CurveBounds`, the sum over all epochs and the file only in `SharpBounds` of the theorems, with a limit for each assignment (8) |
| thm:below | 16.3 | Short/ThePieces:the_below, Short/PlanBelow:BelowText | same | every tape, every `t`, no term `n` (8); also `κ ≤ κ_B / c`. The powers of `n` are given to the program |
| thm:above-third | 16.4 | Short/TheMore:the_above, Short/ShortMore:AboveShort | same | every tape, every `t`, no term `n` (8) |
| lem:two-cells | 17.1 | PaperText/XGapText:lem_two_cells | same | |
| cor:lists | 17.2 | Short/ShortListsSharp:the_lists_sharp, Short/ShortListsSharp:the_third_lists_sharp, Short/TheMore:the_above_lists, Short/ShortListsSharp:ListsSharp, Short/ShortListsSharp:ThirdListsSharp, Short/ShortListsAbove:AboveListsShort, PaperText/XGapTradeMain:list_trade, PaperText/XGapSpec:ListTradeText, PaperText/XGapSpec:ListBounds, PaperText/QSizes:Fit, Curve/AGrowStatements:ListsBounds, Short/ShortListsPrompt:ListsPrompt | same | for all four theorems the first `t` updates have no term `n` or `n^(1+ε)`, for every tape and every `t`. The program knows a number `z` that is less than all values; the text has a symbol `⊥`. thm:one-level is `list_trade`, which allows `n^(3/7) ≤ S ≤ n`; its query bound `(n/S²)⁴ + √(n/S)` is that of the text for `S ≥ √n`. `list_trade` is about `tradeText`, not `thePieces` |
| cor:growth | 17.3 | Short/TheMore:the_grow, Short/ShortLists:GrowShort, Curve/AGrowStatements:GrowBounds | same | the random bits are one long tape: `≲ 1` new bits for each build |
| contract | | Short/ClaimsDefs:Side, Short/ClaimsDefs:Side.Good, Curve/Basic:Screen.Good, Short/ClaimsGood:TermView.Good, Short/ClaimsGood:LayerView.Good, Short/ClaimsGood:GView.Good, Short/ClaimsCalcDefs:Desk.Good, Short/ClaimsCalcDefs:Parts.Good, Short/ClaimsGroupDefs:At, Short/ClaimsGroupDefs:Quest.Ok, Short/ClaimsGroupDefs:Quest.Before, Short/ClaimsGroupDefs:Block.Ok, Short/ClaimsGroupDefs:RepOk, Short/ClaimsGroupDefs:Told, Short/ClaimsGroupDefs:groupN, Short/ClaimsGood:Life.Right, Short/ClaimsUnits:Life.Ok, Short/ClaimsUnits:InUnit, Short/ClaimsUnits:LegClaims, Short/ClaimsUnits:LowClaims, Short/ClaimsUnits:LeafClaims, Short/ClaimsUnits:BottomClaims, Short/ClaimsAll:Pieces.Ok, Short/ClaimsParts:GroupOk, Short/ClaimsParts:LegOk, Short/ClaimsParts:CrossOk | words | |
| sizes | | Short/ShortSizeKitAll:the_sized_kits, Short/ShortSizeAll:the_sized_units, Short/ShortSizeAll:the_sized_core, Short/ShortSizeKitLeg:legKit_sized, Short/ShortSizeKitLow:lowKit_sized, Short/ShortSize:CurveSized, Short/ShortSizeRun:OuterSizes, Short/ShortSizeTower:towerNum, Short/ShortSizeAll:unitsNum, Short/ShortSizeKitNum:KitNum, Short/ShortSizeKitLow:LowNum | thm:main, in parts | "all other stored numbers have `O(log n)` bits": which ones, and when, is in remark 11 |
| uniform | | Short/ShortUniformThe:the_curve_uniform, Short/ShortUniformThe:the_below_uniform, Short/ShortUniformThe:the_above_uniform, Short/ShortUniformThe:the_third_uniform, Short/ShortUniformThe:the_plain_uniform, Short/ShortUniformThe:the_cells_uniform, Short/ShortUniformThe:the_lists_uniform, Short/ShortUniformThe:the_third_lists_uniform, Short/ShortUniformThe:the_above_lists_uniform, Short/ShortUniformThe:the_grow_uniform, Short/ShortUniformCurve:CurveUniform, Short/ShortUniformAbove:BelowUniform, Short/ShortUniformAbove:AboveUniform, Short/ShortUniformMore:PlainUniform | more than the text | one program for all `n` (12) |
<!-- end of table -->

## Numbered equations that are used as statements

<!-- equations -->
| label | no. | Lean | compared | what is different |
|---|---|---|---|---|
| eq:swap | 3 | PaperText/ATransfer:eq_swap | same | |
| eq:below-answer | 5 | PaperText/EGrid:eq_below_answer | same | |
| eq:route | 6 | PaperText/EScores:eq_route | same | |
| eq:offer | 16 | PaperText/EScores:eq_offer | same | |
| eq:pivots | 15 | Short/ClaimsCross:Cell.Ok | same | as `W Λ ≲ m_*` for the cells of a crossing |
| eq:layercost | 17 | Curve/PTextSmall:layer_cost | same | |
| eq:exchange | 19 | PaperText/ACertificateMain:eq_exchange, Curve/LTextProduct:exchange | same | |
| eq:runs | 20 | Curve/RLines:linesT_spec | same time | the program does not join neighbouring runs, so it has `≲ ℓ + P` runs; `≤ ℓ + 2k` only where they are joined (`lem_along`) |
| eq:steep | 29 | Short/Steep:Om, Short/Steep:Om_big | same | |
| eq:potential-max | 33 | Short/OldRowMath:Data.Ok.pot_max, Short/OldRowMath:Data.Ok.pot_nonneg | same | |
| eq:potential-sum | 34 | Short/OldRowMath:Data.Ok.pot_sum | same | |
| eq:enter | 35 | Short/OldRowMath:Data.Ok.enter | weaker by a constant | each of the two differences is at most `osc_l + osc_r`; the text has `osc_l` for one and `osc_r` for the other. The bound of the potential is the same |
| eq:contact-order | 40 | Short/Contacts:contact_order | same | |
| eq:lost | 41 | Short/ContactsLost:lem_lost, Short/ContactsLost:lost_eighth, Short/ContactsLost:Reports | same | `n` large is the hypothesis `8(6κ+1) ≤ L²`; "reports nothing" costs one more `ηQ` |
| eq:two-rectangles | 46 | Short/InputsText:inputs_ok | inside a proof | |
| eq:sizes | 48 | Short/ClaimsRoot:Sizes, Short/ClaimsTop:periodOf | same (7) | any `h` with `(g/2)^h ≥ n`, not only the least |
| eq:size | 49 | Short/ClaimsGood:sizeOf, Short/ClaimsGood:lifetime | same | |
| eq:quota | 50 | Short/CellsCost:cells_ok, Short/ClaimsCross:CellsOk, Short/ClaimsCross:Cell.Ok | same | |
<!-- end of equations -->

Only notation, or a step inside of a proof, so without a row: <!-- notation --> eq:beta, eq:slab, eq:crossing, eq:legs, eq:cases, eq:mask, eq:ends, eq:inputs, eq:bins, eq:draws, eq:slack, eq:valley, eq:diff, eq:clamp, eq:either, eq:dual-diff, eq:moved, eq:hull, eq:guard, eq:potential, eq:two-products, eq:edge-contacts, eq:at-edge, eq:bracket, eq:artificial <!-- end of notation -->.
The equations inside of a lemma (eq:pass, eq:loss, eq:pick-time, eq:compress, eq:group-points, eq:calc, eq:sweep, eq:advance, eq:below) belong to the row of the lemma.

## Remarks

1. The Lean program works in a model where the keys come in through comparisons and copies only; this is seen in the program, no theorem says it. The adversary is a function of the answers so far. An adversary with random bits of its own is the average over such functions, as in the text.
2. In the paper `V` is always a multiple of `M` (`M⌊S/M⌋`, `2MSgx`), so nothing is missing for the theorems.
3. The desk, the terms and the helpers are a contract (`At`). That the parts fulfil it is proved in other theorems. A helper `c` has at most `c_φ k_c` flags and a price of at most `c_ρ k_c`, so `Σ P_c` is written `c_ρ Σ k_c`. The text has arbitrary numbers `C_c ≤ P_c`. All contracts also assume that the sample is dense at all dates (`Truth.Ok`). So `lem:fixed` and `lem:inputs` are proved only for such samples; the text needs no sample there.
4. For one calculation the sums of the text say more if the helpers have different rates. The paper uses thm:calc only through lem:recurrence, where all helpers have the same rates `Λ_* g` and `Λ_* g²`. For these both forms say the same. The version with sums is proved in the text only.
5. Under eq:sizes `16 ≤ g`, `Mg² ≤ S` and `S² ≤ n`; the text has only `2 ≤ g ≤ S`. The paper uses the lemma only for units, where both conditions hold.
6. (a) Lean: with `j` levels left at most `S (g/2)^j + S` points; the text has `(2/g)^{h-j} n + S`, which is not larger. On the last level both are at most `2S`. (b), the levels inside of a unit, and (d) are parts of the contracts: `CrossClaims.birth` is `≤ K (1 + m + S²)`, `GroupClaims.birth` is `≤ K (1 + m + g p)`. The fields `run` have the sum over all events.
7. `S⌈n/S²⌉` is at least `⌈n/S⌉` and at most `2n/S` for `S² ≤ n`. No bound changes.
8. `SharpBounds` is `CurveBounds` (right answers, preprocessing, space, queries) and `Prompt`: for every tape and all `t` the first `t` assignments take at most `D t U` steps. The frame (`ShortFrameDefs`) starts with credit 0 after preprocessing. Its limits are `U` for each assignment, with its events and the builds between them; the text has `S` for each event. Every prefix of assignments has the same bound in both.
9. `calc_done` bounds the flags by `(t + c_φ) k`, and the contract does not say that each event concerns a helper, so nothing bounds `c_φ k` by `Σ C_c`. The sums need a contract with a rate for each helper, through all three group lemmas and thm:calc. One could put all helpers together into one and get a `Step`, but that is `calc_fits` in other words.
10. The text now assumes in general that lists, `k`, `P` and `Θ` are at most `n^{O(1)}` (section 3). Lean has `n` in place of the power, or a bound for the logarithm. As `n` is free in these lemmas, one uses them with the power in its place; `L` grows by a constant factor.
11. **Sizes of numbers.** `the_sized_uniform` has no hypothesis. It is about thm:main and the program `theCurve N` of the row `uniform`, and contains `the_curve_uniform`. It is not about thm:below and thm:above-third by themselves, lists, or growing lists. For `0 < α ≤ 1`, `ε`, `B` there is one exponent `e`, for all `n ≥ N.n₀`. The numbers computed at the start are at most `(n+2)^(C+k+7)`.
    * *`α ≤ 1/2`, `n` at least a constant.* **For every tape and every `t`:** the numbers of the file and of the outer frame are at most `(n+t+2)^e`. **For `t ≤ n^B`, with probability at least `1 - n^(-B)`** (one event together with "all answers are right"), after each of the first `t` operations also: counters, dates and logs of all groups; the records for queries; what a group shows (boxes, points, scores, pivots); in the units of all levels the places, cuts, cells, pivots and base points, the leaf but for the lists below, the bottom unit, the fixed dates; and the desks of the leg and low calculations: profiles, weights, stores of maxima, versions, thresholds, signed rectangles (`KitNum`, `LowNum`).
    * *`α > 1/2`, `n` at least a constant.* For every tape: the stored numbers are at most `(n+2)^e`, and the limits have their own explicit bound (`TradeSizes`).
    * *Smaller `n`.* Brute force on the array; nothing is said.
    * **Only by reading:** the values of the array; numbers that exist only during one operation; what stored functions return (scores of the birth, old rows, one-column structures, desks of cold starts in low calculations, the last helper, old states of the fixed dates); in a leaf the lists of rectangles changed since the save, but for their keys, and the versions that the cells keep; the `rows` of the terms that the outermost group shows; the views in the dictionary of a low group, but for their rectangles. The numbers of the items of a low group are bounded by the length of their array only. For the units nothing is said on a tape with a wrong answer or a sample that is not dense, or for `t > n^B`.
    * Dates and unused limits count from the start, so the bounds are powers of `n + t`: `O(log n)` bits for `t ≤ n^B` only.
12. In the row `uniform` one program `theCurve N` serves all `n`. Its ten constants are natural numbers that do not depend on `n`; it computes `S`, `g` and the limits itself, and these steps are counted. In thm:below and thm:above-third `S` is an input. The paper names these theorems. In those without `_uniform` the numbers are given to the program. A second reader has read the statements and the programs of the row, not the proofs.

## What Lean says that the text does not
* The vote: `vote_sharp` and `VoteExample`; the runs in `GroupHighVote.lean` show it with the program itself.
* `SharpBounds` holds for every tape, also if the high terms are not dense. `Outer.Good` is only about tapes with a dense sample; for the others the limits of the frame give the bounds.
