# `A*.lean`: lemma of the text -> Lean

Last run: all files accepted in their present text, 252 theorems, axioms only `propext`, `Classical.choice`, `Quot.sound`. "Steps" =
steps of the library's cost model (`RangeLIS/CostModel.lean`). `L = ⌊log₂(n+2)⌋+1`.

| label | Lean theorem | proved from | difference to the text | time part |
|---|---|---|---|---|
| lem:transfer | `lem_transfer_a`, `_b`, `_c`; `eq_swap` | `Corridor.isTransfer_T`, `concatStmt`, `T_monge` | none | - |
| lem:winners | `lem_winners` | new | none | - |
| lem:interval | `lem_interval`; `printed_false`, `printed_true` | new | "interval" among the columns with a feasible row (A1) | - |
| (eq:crossing), its uses | `crossing_transfer`, `crossing_transfer'`, `crossing_weight`, `crossing_groups` | new | none | - |
| lem:switch | `lem_switch_build`, `_column`, `_interval`, `_repair` | new (tree and procedures written for this; the binary search is `TreeAlg.searchS`). `Corridor.swBuild` was not used: one special score, one switch for each node | λ ≥ 1 (A2); explicit constants. These four are for rows feasible *from* `j_i` on. For "*up to* `j_i`": `lem_switch_up_build`, `_column`, `_interval`, `_repair` (`ASwitchUp.lean`, by reversing both orders as the text says) | proved in steps: 41·mλ(λ+τ); 3(λ+τ); 20·λ(λ+τ); 44·λ²(λ+τ) for each seam, plus 1. "Up to": twice these constants |
| lem:static | `lem_static`, `lem_static_Y`, `lem_static_ranks`; `Cube.Static.rankArray`, `ask_ranks`, `static_structure`, `phi_counts` (`MStaticT0.lean`) | `Corridor.kerAt_val`, `kerBuild_cost`, `kerAt_cost`; `wQuery_correct`, `wBuild_cost`, `wQuery_cost`; the ranks: new | none in the procedure: the heights are sorted, `B` is the array of ranks, two binary searches find the ends, and a structure for static range-LIS answers. This structure is our own (a kernel by divide and conquer over the values, and a wavelet tree) and not the cited one, with the same bounds; Section 21 of paper 1 says so | proved in steps: 300(m+1)L², 300 L |
| lem:uncross | `lem_uncross`; `path_max`, `eq_answer`, `eq_reverse`, `revW_append` | `Corridor.Cert.path_min`, `path_max`, `pathVal_min_max`; `joinsStmt`, `flipStmt` | none | - |
| (eq:height) | `eq_height` | new | none | - |
| lem:selector | `lem_selector`; `lem_selector_reverse`, `_candidates`, `_rise` | `Corridor.splitBest_val'`, `splitBuild_cost`, `splitBest_cost` | same procedure, but one switch for each node instead of two | proved in steps: 300(m+1)L³, 300 L²; also for the reversed selector |
| lem:build | `lem_build`, `lem_build_index`, `build_shape` (the groups: exactly `K` members except the last; the number of nodes on each level) | `V7.buildK_spec`, `W8.buildK_fan`, `W8.cost_*`; the sum: new | a leaf also holds its present word with its structure | proved in steps: 13000(n+1)K L⁴ |
| lem:one-edit | `lem_one_edit_a`, `_b`, `_c` | a: `Corridor.EditsAux.ins_word` with a new last step; b: `Ins.mask`; c: `Ins.gain_bit`, `gain_convex` | none | - |
| lem:count | `lem_count_a`, `_b`, `_c` | `Corridor.runsStmt`, `nonconstStmt`, `gainStmt` | none | - |
| lem:between | `lem_between_weights`, `_pairs` | `Corridor.Cert.exists_betweenW`, `exists_between` | none | - |
| lem:meet | `lem_meet_weights`, `_pairs` | `Corridor.Cert.const_eq`, `meetW_eq`, `meet_eq` | none | - |
| lem:apart-feasible | `lem_apart_feasible` | `Corridor.apartStmt` | none | - |
| lem:exchange | `lem_exchange_weights`, `_pairs`; `eq_exchange`, `exchange_crossing_child`, `exchange_pairs_backward` | `Corridor.Cert.startW_mono`, `start_mono`, `end_mono` | none (the backward form has a direct proof instead of the reversal) | - |
| thm:certificate | `thm_certificate_a`, `thm_certificate_b` | a: the lemmas above; b: `Corridor.certStmt` | none, exactly the conditions of the text | - |
| rem:needed | `rem_needed_corner`, `rem_needed_snapshot` | new | none | - |
| (not in the text) | `pairs_needed`, `weights_needed`, `certificate_same_side` | new | A4, A5 | - |
| lem:jump | `lem_jump` | `Corridor.IsTransfer.jump` | none | - |
| lem:grid | `lem_grid_quad` (`MSide.lean`); `V_card`, `Cube.Static.grid_card` | `lem_grid_of` | none; coordinates `4j`, `4j+2` as in the text. `lem_grid` is the same for `2j`, `2j+1` | size of `V` only |
| lem:side | `lem_side`, `lem_side_a`, `lem_side_b` (`MSide.lean`); for the array of the program `Cube.Static.side_mono`, `side_link` | `chain_monge`, `lem_grid_quad` | none | - |

Definitions of Section 2 of paper 1: `ADefs.lean`, `ADefsRows.lean`, `ADefsPaths.lean`, `ADefsCert.lean`, `ADefsPlane.lean`.

## Claims without a number

| place | claim | Lean theorem | difference | time part |
|---|---|---|---|---|
| Section 13 of paper 1, `sec:install` | `2m+1` leaves; the present words together are the word of the present array; at most one deletion in a cell, only insertions in a gap; at most `2e` edits; for every node (consecutive leaves) first deletions, then insertions, all states are words, their number is the sum over the leaves | `install` (`Edits` for every node, the hypothesis of `lem:count`) | none | none stated there |
| same | which gap a new height enters; "if it is equal to one of them, … the key of the cell at `h` itself" | `install_gap`, `keyAt_inj` | none | - |

`lem:static-scores` with its time, for the program of the text: `Cube.Static.lem_static_scores_text`, `MAP_M.md`, section 2. `AStaticRest*.lean` proves the paragraphs of the older text (`sources_interval`, `prefers_later`, `exists_gamma`,
`link_spec`, `follow_links`, `one_half`, `children`, `exists_contract`, `scores_from_candidates`, `static_rest`, `static_reading`). The theorems are true, but the text does not say this any more. The balanced search tree over `n` positions
exists with height `≤ ⌈log₂(n+1)⌉` (`exists_balanced`); so with `V_card`, `|V| ≤ (2m+r)·⌈log₂(n+1)⌉`.
