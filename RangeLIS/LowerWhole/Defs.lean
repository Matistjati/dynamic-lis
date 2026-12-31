module

public import RangeLIS.LowerFinal.Defs
public import RangeLIS.LowerWhole.Band.Bounds

/-!
# The OMv lower bound for whole-array LIS: model and algorithm (deterministic part)

Trusted surface. Paper: Section 11 of paper 1. The model is that of
`RangeLIS/Lower/InferDefs.lean` (abstract data types whose operations return their own cost) and
`RangeLIS/Lower/InferHKNS.lean` (`OMvAlg`, `OMvCorrect`, `OMvFast`, `OMvConj`).

## The structure (read this)

`WLStruct`: a state type and three operations: `build a` (preprocess an array of integers),
`assign s p y` (`A[p] := y`) and `report s` (the length of a longest strictly increasing
subsequence of the **whole** array; may change the state). There are no subarray queries.
`exec` runs a sequence of operations and adds the costs. `lengths a ops`: the right answers.

The hypotheses are only about non-empty arrays of length `N` with values in `{1, …, 2N}`
(`SmallArr`) and sequences in which every assignment has `p < N` and a value in `{1, …, 2N}`
(`WholeOps`):
* `CorrectUpTo f`: the answers are right up to `f`. `CorrectW` is the case `f = id`;
* `CostW cP KP U Q`: preprocessing and a sequence with `t_u` assignments and `t_q` reports cost
  together at most `KP·N^cP + t_u·U(N) + t_q·Q(N)`;
* `Rate U a`: `U(N) ≤ N^(a + o(1))`, up to a constant factor. `rate_rpow` and `rate_eta`
  (`Main.lean`): it holds for `c·N^a` and for `c·N^(a + η(N))` with `η → 0`.

## The algorithm

* `Prog`: how one tile is run. For a `Block` (`Band/Product.lean`: a Boolean matrix with rows
  `1..C` and columns `(a, r)`, `a ≤ A`, `r ≤ B`), `init` is the first array, `ops v` the operations
  for a vector `v`, `read` makes the `C` bits of the product from the answers, `mod` is what it
  uses of an answer, and `sz`, `nA`, `nR` bound the length of the array and the numbers of
  assignments and reports for one vector. No operation depends on an answer.
* `lenProg`: the construction without a marker (remark Remark 11.4 of paper 1 of the paper, exact lengths):
  write all candidates, then for each row `j` move both end lists to row `j` and read one length.
  Bit `j` is one iff the length is at least `target j` (`Block.query_iff`).
* `detTile kb P D`: one tile with the structure `D`.
* `tiled kb z T`: the `n × n` matrix in `⌈n/c⌉ · ⌈n/(cb)⌉` tiles with `c` rows and `c·b` columns,
  zero outside the matrix. An output bit is the OR of the bits of the tiles in its row.
* For `n, H ≥ 1`, `sizes x y H n` gives `c = t^x` and `b = t^y` for the largest `t` with `t^H ≤ n`.
* `wholeAlg kb x y H D`: all together, with `lenProg`. Computable for computable `D`.

## Charges

All costs are declared. `kb` is the charge for one unit of the reduction's own work. Every `kb ≥ 1`
covers the work listed here up to a constant factor. With `kb = 0` this work is free, also reading
the input and writing the output, and only the structure's own costs remain.

1. `detTile`, preprocessing: the build, plus `kb·(N + 1)²` for the array of length `N`, generated
   from the bits of the matrix, and the tables: the positions of the candidates, for each row the
   positions that change, with their values, and the thresholds. Each is one pass over at most `N`
   cells, and there are fewer than `N` rows. A structure from `Auto.lean` also pays for the first
   assignment `A[0] := A[0]` here, in the build.
2. `detTile`, one vector: the structure's own cost, plus `kb·(number of operations + 1)`: one table
   lookup for each assignment (for a candidate also one bit of `v`), and for each report one
   comparison and one OR into the bit of the row.
3. `tiled`, preprocessing: the tiles, plus `kb·(n² + number of tiles + 1)`: reading the matrix, the
   indices of the tiles, and the numbers that depend only on `n`: `root H n` by binary search, `c`,
   `b`, and for `RDefs.lean` the size bound, the number of copies and the budgets. The zeros outside
   the matrix are bounds checks.
4. `tiled`, one vector: the tiles, plus `kb·((c + 1)·number of tiles + n + 1)`: reading the vector,
   the OR of the `c` bits of each tile into the output, and the output itself.

The charge is not the cost of the Lean code as written. `step` computes the operations of a vector
again from the block, `changes` (`Marker.lean`) scans whole arrays, lists are indexed from the
front, and `tiled` calls the step of a tile for each output bit. An implementation reads the stored
tables, uses arrays and makes each step once. That this can be done is by reading.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final

/-! ### Structures for the whole array -/

/-- An operation: the assignment `A[p] := y`, or a report of the length for the whole array. -/
inductive WOp where
  /-- `A[p] := y` -/
  | assign (p : ℕ) (y : ℤ)
  /-- the length of a longest strictly increasing subsequence of the whole array -/
  | report

/-- A dynamic structure for the LIS of the whole array; every operation returns its cost. -/
structure WLStruct where
  /-- the states -/
  State : Type
  /-- preprocessing of an array of integers: initial state and cost -/
  build : List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- the length for the whole array: (answer, next state) and cost -/
  report : State → (ℕ × State) × ℕ

/-- Run a sequence of operations: final state, answers in order, total cost. -/
def WLStruct.exec (D : WLStruct) : D.State → List WOp → D.State × List ℕ × ℕ
  | s, [] => (s, [], 0)
  | s, WOp.assign p y :: ops =>
    let r := D.assign s p y
    let t := D.exec r.1 ops
    (t.1, t.2.1, r.2 + t.2.2)
  | s, WOp.report :: ops =>
    let q := D.report s
    let t := D.exec q.1.2 ops
    (t.1, q.1.1 :: t.2.1, q.2 + t.2.2)

/-- The array after a sequence of operations. -/
def after : List ℤ → List WOp → List ℤ
  | a, [] => a
  | a, WOp.assign p y :: ops => after (a.set p y) ops
  | a, WOp.report :: ops => after a ops

/-- The right answers: `lis` of the whole array at every report. -/
def lengths : List ℤ → List WOp → List ℕ
  | _, [] => []
  | a, WOp.assign p y :: ops => lengths (a.set p y) ops
  | a, WOp.report :: ops => lis a :: lengths a ops

/-- Number of assignments. -/
def nAssign : List WOp → ℕ
  | [] => 0
  | WOp.assign _ _ :: ops => nAssign ops + 1
  | WOp.report :: ops => nAssign ops

/-- Number of reports. -/
def nReport : List WOp → ℕ
  | [] => 0
  | WOp.assign _ _ :: ops => nReport ops
  | WOp.report :: ops => nReport ops + 1

/-- Every assignment is inside an array of length `N` and has a value in `{1, …, 2N}`. -/
def WholeOps (N : ℕ) (ops : List WOp) : Prop :=
  ∀ p y, WOp.assign p y ∈ ops → p < N ∧ SmallVal N y

/-- The answers are right up to `f`, on non-empty arrays with values in `{1, …, 2N}` and sequences
with `WholeOps`. -/
def WLStruct.CorrectUpTo (D : WLStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    (D.exec (D.build a).1 ops).2.1.map f = (lengths a ops).map f

/-- **Correct**: every report is the length of a longest strictly increasing subsequence of the
whole array (non-empty arrays with values in `{1, …, 2N}`, sequences with `WholeOps`). -/
def WLStruct.CorrectW (D : WLStruct) : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    (D.exec (D.build a).1 ops).2.1 = lengths a ops

/-- **Amortised cost**: preprocessing, `t_u` assignments and `t_q` reports together cost at most
`KP·N^cP + t_u·U(N) + t_q·Q(N)`. -/
def WLStruct.CostW (D : WLStruct) (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    ((D.build a).2 : ℝ) + ((D.exec (D.build a).1 ops).2.2 : ℝ) ≤
      KP * (a.length : ℝ) ^ cP + nAssign ops * U a.length + nReport ops * Q a.length

/-- `U(N) ≤ N^(a + o(1))` up to a constant factor: for every `a' > a` there is `c` with
`U(N) ≤ c·N^a'` for all `N ≥ 1`. -/
def Rate (U : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ a' : ℝ, a < a' → ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ a'

/-! ### One tile -/

/-- How a tile is run (header, "The algorithm"). -/
structure Prog where
  /-- the first array -/
  init : Block → List ℤ
  /-- the operations for a vector -/
  ops : Block → Vector → List WOp
  /-- what is used of an answer -/
  mod : ℕ → ℕ
  /-- the bits of the product, from the answers -/
  read : Block → List ℕ → List Bool
  /-- bound on the length of the array, for `c` rows and `c·b` columns -/
  sz : ℕ → ℕ → ℕ
  /-- bound on the number of assignments for one vector -/
  nA : ℕ → ℕ → ℕ
  /-- bound on the number of reports for one vector -/
  nR : ℕ → ℕ → ℕ

/-- An algorithm for one tile: preprocessing of a block, and one step for each vector, which returns
the bits of the product; both return their cost. -/
structure TileAlg where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  pre : Block → State × ℕ
  /-- one vector: (bits, next state) and cost -/
  step : State → Vector → (List Bool × State) × ℕ

/-- One tile with the structure `D` (charges 1 and 2). -/
def detTile (kb : ℕ) (P : Prog) (D : WLStruct) : TileAlg where
  State := Block × D.State
  pre b :=
    let arr := P.init b
    let s := D.build arr
    ((b, s.1), s.2 + kb * (arr.length + 1) ^ 2)
  step st v :=
    let ops := P.ops st.1 v
    let e := D.exec st.2 ops
    ((P.read st.1 (e.2.1.map P.mod), (st.1, e.1)), e.2.2 + kb * (ops.length + 1))

/-! ### The program without a marker -/

/-- A list of assignments as operations. -/
def writeOps (ws : Writes) : List WOp := ws.map (fun w => WOp.assign w.1 w.2)

/-- The operations of a frame (`Band/Batch.lean`): its assignments, then one report. -/
def Frame.ops (r : Frame) : List WOp := writeOps r.script ++ [WOp.report]

/-- The operations of a request (`Band/Rounds.lean`): the setup, then its frames. -/
def Request.ops (q : Request) : List WOp := writeOps q.setup ++ q.rows.flatMap Frame.ops

/-- The construction without a marker: for each row one length, compared with `target`. -/
def lenProg : Prog where
  init b := b.state Block.zeros
  ops b v := Request.ops (b.plan v)
  mod := id
  read b ans :=
    List.zipWith (fun (r : Frame) (l : ℕ) => decide (r.threshold ≤ (l : ℤ)))
      (b.sweep b.C.toNat) ans
  sz c b := 2200 * c ^ 3 * b
  nA c b := 332 * c * b
  nR c _ := c

/-! ### The square matrix in tiles -/

/-- Tile sizes: `c` rows, `c·b` columns. -/
structure Sizes where
  /-- number of rows, and of candidate lists -/
  c : ℕ
  /-- number of columns for each candidate list -/
  b : ℕ
  /-- at least one -/
  hc : 1 ≤ c
  /-- at least one -/
  hb : 1 ≤ b

/-- The `n × n` matrix with rows and columns numbered from 1, zero outside. -/
def inM (n : ℕ) (M : ℕ → ℕ → Bool) : Matrix := fun i k =>
  decide (1 ≤ i ∧ i ≤ n) && decide (1 ≤ k ∧ k ≤ n) && M (i.toNat - 1) (k.toNat - 1)

/-- The vector with coordinates numbered from 1. -/
def inV (v : ℕ → Bool) : Input := fun k => v (k.toNat - 1)

/-- Tile `(x, y)`: rows `x·c + j`, columns `y·c·b + (a − 1)·b + r`. -/
def tileBlock (n : ℕ) (z : Sizes) (M : ℕ → ℕ → Bool) (x y : ℕ) : Block where
  C := z.c
  A := z.c
  B := z.b
  M j a r := inM n M (x * z.c + j) (y * (z.c * z.b) + (a - 1) * z.b + r)
  cp := by exact_mod_cast z.hc
  ap := by exact_mod_cast z.hc
  bp := by exact_mod_cast z.hb

/-- The part of the vector for the tiles `(·, y)`, zero outside the matrix. -/
def tileVec (n : ℕ) (z : Sizes) (v : ℕ → Bool) (y : ℕ) : Vector := fun a r =>
  let k : ℤ := y * (z.c * z.b) + (a - 1) * z.b + r
  decide (1 ≤ k ∧ k ≤ n) && inV v k

/-- The `n × n` matrix in tiles of size `z n` (charges 3 and 4). -/
def tiled (kb : ℕ) (z : ℕ → Sizes) (T : TileAlg) : OMvAlg where
  State := ℕ × (ℕ → ℕ → T.State)
  pre n M :=
    let X := nBlk n (z n).c
    let Y := nBlk n ((z n).c * (z n).b)
    let P := fun x y => T.pre (tileBlock n (z n) M x y)
    ((n, fun x y => (P x y).1),
      (∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, (P x y).2) + kb * (n * n + X * Y + 1))
  step st v :=
    let n := st.1
    let c := (z n).c
    let X := nBlk n c
    let Y := nBlk n (c * (z n).b)
    let R := fun x y => T.step (st.2 x y) (tileVec n (z n) v y)
    (((List.range n).map (fun i =>
        (List.range Y).any (fun y => (R (i / c) y).1.1.getD (i % c) false)),
      (n, fun x y => (R x y).1.2)),
      (∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, (R x y).2) + kb * ((c + 1) * (X * Y) + n + 1))

/-- The largest `t ≥ 1` with `t^H ≤ n` (for `n, H ≥ 1`). -/
def root (H n : ℕ) : ℕ := max 1 (iroot H n)

/-- Tiles with `c = t^x` and `b = t^y`, `t = root H n`. -/
def sizes (x y H n : ℕ) : Sizes :=
  ⟨root H n ^ x, root H n ^ y, Nat.one_le_pow _ _ (show 1 ≤ root H n from le_max_left _ _),
    Nat.one_le_pow _ _ (show 1 ≤ root H n from le_max_left _ _)⟩

/-- The exponents that the reductions choose. With them `c² ≤ b` and a tile has at most `n`
columns. For `2x ≤ y` every run stays inside the hypotheses about the structure, also inside the
size bound that a randomised structure is given (`runs_inside`, `RGood.lean`). -/
def TileExps (x y H : ℕ) : Prop := 1 ≤ x ∧ 2 * x ≤ y ∧ x + y ≤ H

/-- **The OMv algorithm** made from a structure for the whole array. -/
def wholeAlg (kb x y H : ℕ) (D : WLStruct) : OMvAlg :=
  tiled kb (sizes x y H) (detTile kb lenProg D)

end RangeLIS.Lower.Whole
