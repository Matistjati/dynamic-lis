# The structures for all inputs of a small piece: from the text to Lean (`I*.lean`)

Files `RangeLIS/PaperText/I*.lean`. Namespace `RangeLIS.PaperText.Below`. Library names are relative to `RangeLIS.BelowHalf` or `DynLIS.CubeBlock`.

| Label | Lean theorem | Proved from | Difference to the text | Time part |
|---|---|---|---|---|
| `lem:general` (a) | `lem_general_a_full` | `stripGood`, `faceShort` | none; at most `1606 S` products | **proved**: build `C lg^e (m+1)`, event `C lg^e S`, one value `C lg^e` |
| `lem:general` (b) | `lem_general_b_text` (program `legOps legsT`); for any side with `SideGoodT`: `lem_general_b_full` | `sideGoodT` (`NSide.lean`); `faceLegs`; new: `leg_build_fast` | none | **proved**: build `C lg^e (m+1)`, event `C lg^e (S+(r+1)(1+2^k))`, one value `C lg^e` |
| the structures of a small piece | `innerT`, `innerT_is` (`Imported`), `geoGoodT` (`GeoGood`), `innerT_legs`, `innerT_short` | the two rows above; `oneEdit`, `geo_of_one` | none | in the contracts |
| the same for other parts | `innerOf`, `innerWith`, `innerOf_is`, `innerWith_is`, `geoGoodOf`, `geoGoodWith`; `innerK_eq` (the library's case) | library | — | in the contracts |
| `lem:ends`, last claim | `lem_ends_program`, `dir_exact` (program `Mask.build`) | `putAll_holds`, `maskGood`; `eq:ends` new | none. The ends are exact for every list of products; the program also takes empty products and skips them | **proved**: build `P(q+1)`, each reading `P` |
| `lem:ends`, other claims | `lem_ends`, `lem_ends_pieces` (`E*.lean`) | | none | none |
| restriction of a patch | `E.RowEnds.clip`, `E.ColEnds.clip`, `E.Frame.ByPatch.sub` (`E*.lean`); programs `Store.Clip.make`, `.ends`, `.hull` | `clipGood` | none, with the condition `k_0 ≤ k_1+1` | `clipGood` |
| sec:stores, changes and values | programs `SegMap` (constants), `Vec` (additions, minima) | `mapGood`, `vecGood` | none; no store has both kinds of marks | `mapGood`, `vecGood` |
| sec:stores, first and last zero | `store_zeros`, `zeros_program` | `vecGood` | none | **proved** |
| `lem:shared` | `lem_shared` (`E*.lean`); programs `Sel.Tree.make`, `join`, `read` | `Sel.selGood` | none: same tree, same switches, same two binary searches | `selGood` |
| "Rows without points" | `E.enough_rows`, `E.rows_without_points` (`E*.lean`); programs `Sel.edges`, `Sel.buildShort` | | a leaf stands for a run of rows and offers its last row, or the last allowed row of the question. These are the rows that the text compares | `selGood` |
| "Pivots as rows" | `E.pivots_inputs`, `E.pivots_delta` (`E*.lean`); programs `Sel.Two.build`, `Sel.Layer.low2` | | none | `selGood` |
| relevant points, `Γ_0` (paper 1, sec. legs) | `legs_past`, `legs_vertices`, `legs_split`, `legs_scores`, `legs_event`, `legs_length` | library `past_point`, `past_turn`, `score_upper`, `score_lower` | none. The pivot itself is relevant in the turned block | one search per point: in `leg_build_fast` |
| "The list of the pieces" (paper 1, sec. strip) | `sweep_lists`, `sweep_empty`, `sweep_columns`, `sweep_rule`, `sweep_right`, `sweep_product` | library `turns_of`, `gain_of`, `stretch_next` | none in the procedure. **Not in Lean:** the remark in brackets that `𝒳` is never empty for a point in the strip (not used) | `short_event`, in `lem_general_a_full` |
| size of the stored numbers, one side and the legs | `newT_held`, `toggleT_held`, `leg_newT`, `leg_changeT`, `leg_build_fewT`, `leg_event_fewT`, `new_leg_readsT` | library `K8.Held`, `K9.Leg`, `K9.Few`; `legsT` (`NSide.lean`) | the library's constants; for any states and events. For the whole small piece: `LSizeInside.lean` | none |

## Not a gap (said once)
Coordinates are doubled, so vertices and points have different parity. Intervals are half-open in the programs (`[c_0, c_1+1)`, rows `u < s ≤ v`). Monotone functions are stored with a changed sign where that makes them increase. The programs hold lists for sets.
"No such row" is a number outside the grid. The rows of a rectangle are cut to the left side while the list is made, and not afterwards.

## Which programs are the library's
`shortOps`, `stripOps domOps`, `legOps`, `Mask`, `Clip`, `SegMap`, `Vec`, `Sel` are unchanged. The only new program inside `innerT` is the side `legsT` (`NSide.lean`).
