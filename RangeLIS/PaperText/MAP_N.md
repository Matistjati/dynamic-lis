# Strips and the legs of a layer: from the text to Lean (`N*.lean`)

Sources: `RangeLIS/PaperText/N*.lean` (17 files; `NBuild.lean` was changed later, see `MAP_M.md`, section 5).
Namespaces: `RangeLIS.PaperText.Cube` (`NContract`, `NScores`, `NScoresLegs`, the end of `NSide`), `….Cube.Layer` (`NSearch*`, `NLegs`, `NToggle`, `NSel`, `NBuild`, `NSide`), `….Cube.Strip` (`NProduct*`, `NStair`, `NPsi`, `NUpdate`).
"Steps" = steps of the library's cost model. "Program" = what runs in `legsT`, and so in `thm_cube_text`. Names with `K5`, `K6`, `K7`, `K8` are programs of the library (`CubeBlock/`); names `lem_…`, `selector_…`, `update_…`, `eq_…` without a file are in `D*.lean` (see `MAP_D.md`).

**How to read this.** Three kinds of evidence, and they are not the same:
1. *Steps*: a theorem about the counted program: right result and number of steps.
2. *Sentence*: a theorem about the objects of the text (staircases, `K`, `π`), without a program.
3. *By reading*: that a program line does what a sentence says. The docstrings and the tables below say it; no theorem does.

## 1. Lemmas

| Label | Lean theorem | Proved from | Difference to the text | Time part |
|---|---|---|---|---|
| lem:strip | `lem_strip_count`, `_r0`, `_r1`, `_all`; `lem_strip_steps` (`D*`) | new; `stripGood` | none left in the procedure; see section 2 | steps: `u(m+1)` build, `u` read, `u(Λ+2)` update. The term `m'` (sorting the turns) is in `buildT_ok` |
| lem:product | `lem_product` | `kernel_sig`, `split_all`, `ch_join` | none | the product itself: `product_run` |
| lem:strip-selector | `lem_strip_selector_build`, `_source`, `_point` (`D*`); build: `makeT_does`, `makeGoodT` | library's `K5` lemmas | none in the bounds: the build takes `Õ(m_ν+1)`, without the term `r` of the library | steps |
| lem:full | `searchT_val`, for `Low`, `High` as in `askT_val` | `Leads`, `Peak` (`K7`) | none | steps: `searchT_cost`, `editT_ok` |
| (A), strip 1 (the row `s_i` alone) | `first_search` | `searchA`, with `oneT` | none | steps: `firstT_ok` |
| (A), strips `ν₀ ≥ 2` | `later_search` | `searchA` | none | steps: `laterT_ok` |
| `p_i < c` fails: `H_i = ∅` | `far_none` | new | none | in `editT_ok` |
| (B) | `carry_ok` (`K8`) | `K7.passS` | columns that do not see `p_i` are asked, too, and get the answer of their side; the text searches over the others | steps |
| lem:layer (i), (ii), build; (F2) | **`sideGoodT`** (one kind of legs), **`legsT_spec`** (both kinds, window and pivots of the text) | `toggleT_ok`, `buildT_ok`, the reading of `K8` | none | steps: build `Õ(m+r+1+Λ/S)`, reading `Õ(1)`, event `Õ(S+(r+1)(1+D/S))` |
| (F1), (F2) in the whole program | **`scoresT`**, **`scoreBuildT`** | `legsT_spec`, `short_spec` | short windows: the programs `read1`, `event1`, `build1` as before (the list of the pieces: `MAP_I.md`) | steps |

## 2. Appendix B of paper 1, sentence by sentence (namespace `Strip`; programs `K6`)

| Sentence | Theorem on the sentence | Program, and its theorem in steps | Difference |
|---|---|---|---|
| at most `2Λ+2` values | `lem_strip_count` | `lem_strip_steps` (length of the list) | none |
| the number of `ξ ∈ (x,y]` with `π(ξ)` in the columns, from four values of `K` | `halving_count` | `rowsIn` (four readings) | none |
| "halve it again and again, and give up each interval where the number is 0" | - | `rowsIn`: `rowsIn_spec` | none |
| `π(ξ)` by binary search | `update_first_rise` | `strand`: `strand_val`, `strand_cost` | none |
| tree over the positions, four matrices; (eq:node) | `eq_node_a`, `_b`, `_c` | `Tree`, `Kers`, `nodeE`: `nodeE_spec` | none |
| `Σ_π`, product of two permutations, (eq:product) | `Sig`, `IsProduct`; "exactly one": `product_unique` | - | existence comes from `product_run` |
| "It contains a program for it …" | `product_run`: from the lists of two permutations the list of their product, at most `(2N+1)(4k+12(B+1)+10)` steps, `N ≤ 2^B` | `glue` with `RangeLIS.ant`: `glue_spec` | none. The cited algorithm is not formalised and not used |
| `Γ^d`: its position, `Γ^0 = Γ`, `Γ^M = Γ'`, the order | `mid`, `mid_pos`, `mid_zero`, `mid_top`, `mid_mono` | `clampE`: `clamp_reads` | none |
| "under `Γ^d` if and only if `c₁ ≤ d`" | `under_mid` | `lines_lo`, `lines_hi` | none |
| the points of `(l,r]` are the ones between `Γ^l` and `Γ^r` | `slab`, `slab_strip` | `lo`, `hi` | none |
| no point; one point: the values are exchanged | - | `stat_nil`; `oneCells`: `oneCells_spec` | the value for one point is proved for the program only |
| the permutation for `(l,r]` is the product of the two | `build_step` | `stat`: `stat_step` | none |
| delete a position or a key without a point | `delete_position`, `delete_key` | `row_view`, `col_view` (ranks by sorting) | none |
| the missing pairs are the two steps through this position or key | `build_missing` | `ids`, `edgeX`, `edgeY`: `ids_spec` | none |
| time `Õ(m_κ+1)` for one matrix, `Õ(m+1)` for the tree | - | `stat_spec`, `build_ok` | none |
| `π₀(ξ)` for the marked `ξ`, then the range tree | `strip_formula` | `twin`, `fill`: `twin_spec` | one range tree with weights `±1` for the pairs of `π` and of `π₀` |
| the path to `j*`, missing nodes are made | - | `togT`, `open'`: `togT_spec` | none |
| the leaf: 1 or 0 | `leaf_entry` | `newKer` with `leaf = true` (the old value is exchanged) | the program does not ask if `c` appears |
| the two halves of the keys | `halves` | `nodeE` (the larger one) | none |
| turning by 180 degrees | `halves_turn`, `update_turn` | `sideB` a second time, with `-k`, `-s`, `-t` | none |
| few candidates, `λ_j`, (eq:psi) | `update_rows`, `eq_psi` | `climb`, `firstRow`: `climb_spec`, `firstRow_spec` | none |
| losses of at most one, `δ_j` in this order | `cap_max`, `cap_diff`, `cap_min` | `beatCols`: `beatCols_spec` | the program also asks if `(M,k_j)` is not above `v`; the answer never depends on it |
| (eq:Psi) | `eq_Psi` | - | none |
| the two orders, `s'`, `t'`, `Ψ = t' - #{…}` | `Lists`, `Places`, `first_count`, `second_count`, `Psi_product` | `KP.pBuild`, `KP.pQuery`: `sideB_spec`, `sideQ_spec` | none |
| the maximum over `k ≥ k₀`, all together | `new_entry` | `sideQ_spec` | none |
| "for each listed ξ …" | `update_outside`, `update_child` | `patch`: `patch_spec` | none |
| one node in `Õ(Λ+1)`; the update | - | `toggle_ok` | none |

## 3. Section 8 of paper 1, sentence by sentence (namespace `Layer`; programs `K5`, `K7`, `K8`)

| Sentence | Program, and its theorem | Difference |
|---|---|---|
| `Γ_0`, and `Γ_ν` as the highest staircase that has certain points past it | `cornersS`, `layerS`, `cutS` | "stored by their turns": the program stores the points that define the staircase, sorted. A vertex is read by one binary search, as from the turns |
| side ranks, from the structure of lem:static-scores with the source `(0,0)` | `piecesS` in `buildT` | none |
| `d_ν` = value at the build + one weighted range tree for each `ν` | `scoreS`, `boxS` (four weights) | none |
| (eq:step) | `eq_step`; `EnvOk`, `LegOk` | none |
| corner of a node without marked steps, by binary search | `selector_turn`, `selector_corner`; `K5.probeS` | none |
| build of `θ_κ`: values in increasing order, the first `i` by binary search | `K5.bld`, `sweep`; `makeT_does` | none; one array of the pivots for all strips |
| one source: from below, at the nodes with a seam | `K5.shift`: `K5.sourceS` | none |
| one point: two kinds of nodes, from the leaves up; "We sort it by the values once and pass it down from the root" | `K5.fix`, `anew`, `patch` | none |
| the sign is found from the present points | `isNewS` in `toggleT` | none |
| `Legs`, line 1 | `firstT`, `laterT` | none |
| line 2, (A) for each `i` with `p_i < c` | `editT`, `eachT` | none |
| `[t₀,t₁]` | `columnsT`: `columnsT_val` | none |
| `u(t)`, `r₀`, `r₁` from "the sorted list of the pieces of lem:strip" | `K7.lookS` | two sorted lists, one for `r₀` and one for `r₁`, as lem:strip gives them. The paragraph "The list of the pieces" (products of intervals) is used for short windows only |
| `Low`, `High`, "if `u(t) = ∞`, both answers are yes" | `askT` | none |
| `a`, `b`, `H_i = [u(a), b-1]` | `searchT` | none |
| lines 4 to 6 | `enterT`, `carryS`, `crossS`, `liftS` | the loop over `i` is inside of the loop over `ν`; in one strip all selectors are repaired first |
| the states `↑` and `↓` | the old structures stay; `up` chooses which are asked | none |
| "By induction over the strips …" | `enterT_ok`, `stripsT_ok`, `toggleT_ok` | none |
| the build of a layer | `stagesT`, `buildT`: `buildT_ok` | none |
| the first legs in the turned block | `legOps legsT` (`legOps`: `MAP_I.md`) | none |

## 4. Not gaps

* Coordinates are doubled and keys are coded; steps of a staircase are numbered from the middle (`ξ` is `ξ-1-M`); ranks are replaced by shifted numbers where the text says ranks.
* A selector returns the best value; the text says a best row. Only values are compared.
* The inner tree of a range tree is stored for the left half of a node, at the node.
* A node of a strip stays when its last point disappears; the text does not say.
* The numbers `s₀, s₁, t₀, t₁` are found by binary search.
* `legOps` gets a sign from outside and does not use it.
* A layer without pivots stores nothing.
* The programs take readers of the staircases with a price; `buildT_ok` puts in the real one.

## 5. What is not proved

* The link in the tables between a sentence and a program line is by reading (kind 3) where the column with the theorem in steps speaks about `mat`, `Cells`, `IsCol` of the library and not about `K`, `π`. For the matrix itself the link is a theorem (`KM_eq_mat`, `cell_iff`, `lem_strip_steps`).
* No theorem of its own for the steps of one tree node in the words of the text; they are inside of `toggle_ok`.
* The sizes of the stored numbers for `legsT` are in `ISizeSide.lean`, `ISizeLeg.lean`, not here.
* The compiled runs of `legsT` (one layer, whole copies) are described in `MAP_M.md`.
