# Map: text -> Lean (`B*.lean`)

Files: `RangeLIS/PaperText/B*.lean` (sources in ``B*.lean`/src/`). `BIntro` imports `ADefs.lean` of `A*.lean` (increasing subsequence of a subarray, `LISr`). No lemma of `A*.lean` was needed as a `sorry` (no
BNeeds.lean). Namespaces: theorems with a label in `RangeLIS.PaperText`, definitions and helpers in `RangeLIS.PaperText.B`. The procedures are those of the library (`ops n j`, `lvlAt n j`); "time" is always its step
count. "Library" = the proof is a translation of the named library theorem; "new" = proved in this file from more basic facts.

| label | Lean theorem | proved from | difference to the text | time part |
|---|---|---|---|---|
| lem:reqsel | `lem_reqsel` (BConv) | library `jobStmt`, `jobCostStmt` | none | build <= c H L^3, query <= c L^3, one c = 24 cF |
| thm:contract | `thm_contract_a`..`_d`, `contract_no_edits` (BContract) | library `opsStmt`, `opsCostStmt` (count of a), `bisectStmt`, `sweepStmt` | none | - |
| node of thm:contract = node of lem:order | `nodeOK_of_is` (BContract) | new | `Is` (a block stands for the node; thm:contract, lem:step, lem:back) implies `NodeOK` (lem:order, lem:neighbour) | - |
| lem:monotone | `lem_monotone_least`, `lem_monotone_greatest` (BPaths) | library `IsLeast.mono_start`, `IsGreatest.mono_start` | none | - |
| lem:split | `lem_split`, `lem_split_exists` (BPaths) | library `split_mono` | none | - |
| def:canonical, sentences after it | `canonical_exists`, `canonical_optimal`, `canonical_optimal_snapshot`, `canon_unique` | library `canonOptStmt`; sum formula and uniqueness new | none | - |
| lem:order | `lem_order` (BPaths) | library `NbLeft.le_canon` | none | - |
| lem:neighbour | `lem_neighbour` (BPaths) | library `canon_mem_row`, `neighbour_rows` | `0` and `n` allowed as neighbours also when there is an ask before / behind (more general) | - |
| eq:segment-dp | `eq_segment_dp` (BPaths) | new | none | - |
| lem:step | `lem_step`, `lem_step_runs`, and `step_text`: the same for the segments of lem:neighbour, for any number of middle asks (BStepMain); sentences: `mid_of_neighbour`, `mids_before`, `child_backward`, `step_value`, `sum_breaks` | new, from thm:contract (c) at the child; library `kidsStmt`, `chg_edits`, `prefix_edits` | none | - |
| lem:back | `lem_back` (paths), `lem_back_calls` (counts), `round_right` (BBack) | library `sweepStmt`, `bisectStmt`; counts new, with `lanes_runs` | the program calls Ends also at the first child (k calls instead of k-1), where the answer is x | steps of a round <= steps of these calls + passes over lists (part of `lem_back_calls`) |
| lem:test | `lem_test` (BScreen) | library `V8.test_right`, `W5.test_open` | none | - |
| lem:screen | `lem_screen`, `screen_hull` (BScreen) | thm:contract (a); library `V8.spansAt_ok`, `spansAt_le`; group sizes and number of rounds new | none | number of rounds and hulls |
| sec:leaf | `leaf_box`, `leaf_screen` (BScreen) | new; thm:contract (a) | only the paragraph on Screen (the program returns 0 at once when d = 0); for the other two see below | - |
| lem:rounds | `lem_rounds`, `rounds_right`, `rounds_program`; sentences: `gain_of_screened`, `RoundOK.next`, `firstParts_ok`, `uc_bound` (BRounds, BLevel) | library `V6.profGo_spec`, `W6.round_ok`, `gain_breaks`; number of rounds and sizes new | none. The program allows floor(log2(n+1))+2 <= L+1 rounds, which is enough (`rounds_program`) | number of rounds and parts |
| lem:conversion | `lem_conversion` (a, b, c); `conversion_facts`, `conversion_value` (BConv) | library `convertStmt`, (b) new | none | - |
| lem:gain-runs | `lem_gain_runs`, `gain_runs_breaks`, `runs_eq_breaks` (BConv) | library `convStmt`, `job_cost`, `convB_sum` | the program makes 2 pieces for a run of delta, the text 3; so even <= 2H+4d runs | <= 72 cF (N+H+d) L^4 |
| lem:recursion | `lem_recursion_a`, `lem_recursion_b`, `lem_recursion_constants`, `lengths_ok`, `eq_height_tree`, `isF_real` (the hypotheses hold for every array and list of changes) (BCost) | library `opsCostStmt`, `rootPathsStmt_of`; comparison with F_j new | none for the statement. No bound for the lengths of lists of runs is needed. The library's induction has its own constants (c1 = 512 cF, c2 = 3072, c3 = 168) | the lemma itself |
| lem:height | `lem_height`, `eq_uj`, `eq_uj_closed`, `height_steps` (BPhi) | new (real square roots) | none | - |
| thm:snapshot | `thm_snapshot` (BMain), c = 149 | library `corridor_good` | none | yes |
| thm:main | `thm_main` (BMain), c = 153 | library `Headline.Corridor` | "space" is `Wrap.memory`: a number of steps, not of words (see below) | yes |
| thm:worst | `thm_worst` (BMain), c = 153 | library `Headline.CorridorWorst` | "space" is `Worst.memory`: a number of steps, not of words (see below) | yes |
| cor:line | `cor_line`, `cor_line_half` (BMain) | library `Headline.CorridorWorst` | as thm:worst for the space | yes |
| Section 19 of paper 1 | `rebuild_period`, `rebuild_phi`, `rebuild_line` (BMain) | new; `phiStmt` | - | - |

**Space** in thm:main, thm:worst, cor:line. The Lean theorems bound the number of steps that made what is stored: for thm:main the steps since the snapshot in use was made, with its making; for
thm:worst the steps of preprocessing and of all assignments since the snapshot in use was ordered. That this bounds the words that are stored, up to a constant, is by reading (a step writes at most a
constant number of words; `COST_MODEL.md`), as in the text ("at most as many words as its construction has steps"). Not proved in Lean.

**Not in Lean** (sentences of these sections without a label, and without a statement in `B*.lean`):
- paths2, end: a canonical path in the snapshot takes O(kL^2+L^3) time. The library has only the weaker bound unit*(k+1) with a unit of order L^4 (`LvlCost.old`); it is enough for lem:recursion.
- paths2, sec:sweep: Paths needs floor(log2 N)+1 rounds. Only in the program, as its number of allowed rounds, with which lem:back holds.
- sec:leaf, Paths: gamma_1 is monotone, at most N'+2d runs in a round. In the library: `sum_runs` (CostLeaf, even N'+d).
- sec:leaf, certificates: at most u_0 d boxes undecided for each of the two kinds of paths. In the library: `leafCerts_count` (CostLeaf).
- intro, after thm:worst: for thm:main the space is at most (n+1)Phi. Lean has (n+E+1)Phi, for steps.
- rebuild: the space used during an operation.
- lem:back: that `sweepCalls` lists all calls of a round is by reading it next to `sweepGo`; Lean has the bound for the steps of the round.

Conditions can hold: `isF_real` (lem:recursion), `exView_ok`, `ex_node` (n = 5, d = 2), `exReqs_ok`, `exAsks_ok` and the examples in `BExamples.lean`; `exists_block`; the example after `lem_height`.
