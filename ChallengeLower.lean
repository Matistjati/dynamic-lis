module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Prod.Lex
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.WithBot
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Challenge: reducing OMv to whole-array LIS parity in declared cost

The deterministic reduction behind the paper's lower bound, without any OMv assumption.

**In words.** Let `D` be one deterministic structure for all array lengths `N ≥ 1` that, after each assignment `A[p] := y`, reports a number with the same parity as the
length of a longest strictly increasing subsequence of the whole array. For every legal initial array and stream of `t ≥ 0` assignments, let preprocessing and the assignments with
their reports cost at most `KP · N^cP + t · U(N)`, where for some `0 ≤ a < 1/5` we have `U(N) = O(N^a')` for every `a' > a`.
For every `kb : ℕ` there are `x y H` satisfying `TileExps` for which `parityAlg kb x y H D.toW` solves online Boolean matrix-vector multiplication.
For every `n ≥ 1` it preprocesses any Boolean `n × n` matrix and multiplies it with `n` vectors, each before it sees the next, in total declared cost at most
`K · n^(3 - ε)` including preprocessing for some fixed `K` and `ε > 0`.

The paper's OMv conjecture concerns worst-case total time including setup on uniform word RAMs with `Θ(log(n+1))`-bit words. For `kb ≥ 1` it remains to check outside Lean
that such a RAM can implement the construction within a constant factor of its declared cost.

**What to know.** Costs are declared: `D` and the algorithm return a cost with every operation, and there is no machine model. `kb` is the charge for one unit of
the algorithm's own work. `D` must be right only for non-empty arrays with values in `{1, …, 2N}`. `lis` is defined by brute force.

This file is generated: it has the statement and copies of all definitions in it, and imports only Mathlib.
-/

@[expose] public section

/-! ## From `RangeLIS/Spec.lean` -/
section
namespace RangeLIS
/-- Length of a longest strictly increasing subsequence (brute force over all sublists). -/
def lis (l : List ℤ) : ℕ :=
  ((l.sublists.filter (fun s => decide (s.Pairwise (· < ·)))).map List.length).foldr max 0
end RangeLIS
end

/-! ## From `RangeLIS/Lower/InferHKNS.lean` -/
section
namespace RangeLIS.Lower.Infer
open RangeLIS RangeLIS.Lower
/-- An online algorithm for OMv: preprocessing of `(n, M)`, one step per vector returning the
`n` output bits; both return their cost. -/
structure OMvAlg where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  pre : ℕ → (ℕ → ℕ → Bool) → State × ℕ
  /-- one vector: (output bits, next state) and cost -/
  step : State → (ℕ → Bool) → (List Bool × State) × ℕ

/-- Feed the vectors one by one: outputs and total computation cost. -/
def OMvAlg.runFrom (B : OMvAlg) : B.State → List (ℕ → Bool) → List (List Bool) × ℕ
  | _, [] => ([], 0)
  | s, v :: vs =>
    let r := B.step s v
    let t := B.runFrom r.1.2 vs
    (r.1.1 :: t.1, r.2 + t.2)

/-- The `n` bits of `Mv`. -/
def mv (n : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : List Bool :=
  (List.range n).map (fun i => (List.range n).any (fun j => M i j && v j))

/-- Correct on every instance: `n ≥ 1`, any matrix, exactly `n` vectors. -/
def OMvCorrect (B : OMvAlg) : Prop :=
  ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    (B.runFrom (B.pre n M).1 vs).1 = vs.map (mv n M)

/-- Total declared cost (preprocessing plus computation) at most `K·n^{3−ε}` on every instance. -/
def OMvFast (ε : ℝ) (B : OMvAlg) : Prop :=
  ∃ K : ℝ, ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    ((B.pre n M).2 : ℝ) + ((B.runFrom (B.pre n M).1 vs).2 : ℝ) ≤ K * (n : ℝ) ^ (3 - ε)
end RangeLIS.Lower.Infer
end

/-! ## From `RangeLIS/Lower/ChainDefs.lean` -/
section
namespace RangeLIS.Lower.Infer
open RangeLIS RangeLIS.Lower
/-- `⌈n/k⌉` for `k ≥ 1`: the number of blocks of size `k` covering `0..n-1`. -/
def nBlk (n k : ℕ) : ℕ := (n + k - 1) / k
end RangeLIS.Lower.Infer
end

/-! ## From `RangeLIS/LowerSmall/Defs.lean` -/
section
namespace RangeLIS.Lower.Small
open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer
/-- `y ∈ {1, …, 2N}`. -/
def SmallVal (N : ℕ) (y : ℤ) : Prop := 1 ≤ y ∧ y ≤ 2 * (N : ℤ)

/-- Every entry of `a` is in `{1, …, 2|a|}`. -/
def SmallArr (a : List ℤ) : Prop := ∀ y ∈ a, SmallVal a.length y
end RangeLIS.Lower.Small
end

/-! ## From `RangeLIS/LowerFinal/Defs.lean` -/
section
namespace RangeLIS.Lower.Final
open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small
/-- The largest `k ≤ m` with `k^q ≤ m`. -/
def iroot (q m : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ q ≤ m) m
end RangeLIS.Lower.Final
end

/-! ## From `RangeLIS/LowerWhole/Band/Defs.lean` -/
section
namespace RangeLIS.Lower.Whole
structure Data where
  C : ℤ
  A : ℤ
  w : ℤ
  j : ℤ
  ell : ℤ
  M : ℤ → ℤ → ℤ → ℤ
  V : ℤ → ℤ → ℤ
  signed : Bool := false -- subtract M from the middle length in the paid-query version
  ja : 1 ≤ j
  jb : j ≤ C
  Ap : 1 ≤ A
  ea : 1 ≤ ell
  eb : ell ≤ w
  mb : ∀ h a z, 0 ≤ M h a z ∧ M h a z ≤ 1
  vb : ∀ a z, 0 ≤ V a z ∧ V a z ≤ 1

structure Core where
  a : ℤ
  s : ℤ -- 0 is the preceding gate, 1..2C are static layers
  z : ℤ
  x : ℤ
  deriving DecidableEq, Repr

def proper (a z : ℤ) : Prop := (z-a) % 2 = 0

instance (a z : ℤ) : Decidable (proper a z) := by unfold proper; infer_instance

def width (t : ℤ) : ℤ := 8*t+8

namespace Data
variable (d : Data)

def Z : ℤ := 2*d.w+(d.A+1)*(2*d.C+1)
def q : ℤ := 2*d.C+2
def price (δ : ℤ) : ℤ := 8*d.j+4+δ
def layer (s : ℤ) : ℤ := min s (2*d.C+1-s)
def gap : ℤ := 2*d.C+1-2*d.j
def line (a : ℤ) : ℤ := 2*d.ell + a*d.gap
def bit (a z : ℤ) : ℤ := if a = 0 then 0 else d.V a z
def middle (a z t : ℤ) : ℤ := 2*t + if d.signed then -d.M t a z else d.M t a z
def high (a z : ℤ) : ℤ := d.q * d.bit a z

def Gate (u : Core) : Prop :=
  u.s = 0 ∧ proper u.a u.z ∧ u.x = d.high u.a u.z ∧
  (if u.a = 0 then u.z = 2*d.ell
   else 2+u.a ≤ u.z ∧ u.z ≤ 2*d.w+u.a*(2*d.C-1))

def InRun (a s z x : ℤ) : Prop :=
  let t := d.layer s
  if proper a z then
    (1 ≤ x ∧ x ≤ d.middle a z t) ∨
    (d.q < x ∧ x ≤ d.q + width t - d.middle a z t)
  else
    (-(width t-2*t) ≤ x ∧ x < 0) ∨ (1 ≤ x ∧ x ≤ 2*t)

def Static (u : Core) : Prop := 1 ≤ u.s ∧ u.s ≤ 2*d.C ∧ d.InRun u.a u.s u.z u.x

def Valid (u : Core) : Prop :=
  0 ≤ u.a ∧ u.a ≤ d.A ∧ 1 ≤ u.z ∧ u.z ≤ d.Z ∧ (d.Gate u ∨ d.Static u)
end Data
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Band/Sites.lean` -/
section
namespace RangeLIS.Lower.Whole
inductive Site
  | L (z i : ℤ)
  | K (u : Core)
  | R (z i : ℤ)
  deriving DecidableEq, Repr
open Site
namespace Data
variable (d : Data) {u v : Core} {z i w k : ℤ}

def End (z i : ℤ) := 1 ≤ z ∧ z ≤ d.Z ∧ 1 ≤ i ∧ i ≤ d.price 0

def Live : Site → Prop
  | L z i | R z i => d.End z i
  | K u => d.Valid u

def num (z x : ℤ) : ℤ := 10*width d.C*z+x
def key : Site → ℤ
  | L z i => d.num z (-2*width d.C+i-1)
  | R z i => d.num z (2*width d.C+i-1)
  | K u => d.num u.z u.x
end Data
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Band/Path.lean` -/
section
namespace RangeLIS.Lower.Whole
namespace Data
open Site
variable (d : Data) {a z i s r k : ℤ} {f : Site → ℤ} {T : ℤ}

def gateOn (a : ℤ) : Core := ⟨a, 0, d.line a, d.high a (d.line a)⟩
end Data
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Band/Generate.lean` -/
section
namespace RangeLIS.Lower.Whole
def ints (a b : ℤ) := (List.range (b + 1 - a).toNat).map (fun i : ℕ => a+(i : ℤ))

namespace Data
variable (d : Data) {u v : Core} {a s z : ℤ}

instance decRun (a s z x : ℤ) : Decidable (d.InRun a s z x) := by
  unfold InRun
  dsimp only
  split <;> infer_instance

def runList (a s z : ℤ) :=
  ((ints (-width d.C) (2*width d.C-1)).filter (fun x => decide (d.InRun a s z x))).map
    (fun x => Core.mk a s z x)

def layerList (a s : ℤ) := (ints 1 d.Z).reverse.flatMap (d.runList a s)
def body (a : ℤ) := (ints 1 (2*d.C)).flatMap (d.layerList a)

def gates (a : ℤ) :=
  ((ints 1 d.Z).reverse.filter fun z =>
    decide (proper a z ∧ 2+a ≤ z ∧ z ≤ 2*d.w+a*(2*d.C-1))).map
    (fun z => Core.mk a 0 z (d.high a z))

def stage (a : ℤ) := d.gates a ++ d.body a
def rest := (ints 1 d.A).flatMap d.stage
def tail := d.body 0 ++ d.rest
def core := d.gateOn 0 :: d.tail
end Data
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Band/Array.lean` -/
section
namespace RangeLIS.Lower.Whole.Data
open Site RangeLIS
variable (d : Data) {x : Site} {z i : ℤ}

def capacity := 8*d.C+4
def ends (f : ℤ → ℤ → Site) :=
  (ints 1 d.Z).flatMap (fun w => (ints 1 d.capacity).map (f w))

def raw := d.ends L ++ d.core.map K ++ d.ends R
def used : Site → Bool
  | K _ => true
  | L _ i | R _ i => decide (i ≤ d.price 0)

def cap := d.num (d.Z+1) 0
def emit (s : Site) := if d.used s then d.key s else d.cap
def array := d.raw.map d.emit ++ [d.cap]
end RangeLIS.Lower.Whole.Data
end

/-! ## From `RangeLIS/LowerWhole/Band/Product.lean` -/
section
namespace RangeLIS.Lower.Whole
open RangeLIS
structure Block where
  C : ℤ
  A : ℤ
  B : ℤ
  M : ℤ → ℤ → ℤ → Bool
  cp : 1 ≤ C
  ap : 1 ≤ A
  bp : 1 ≤ B

abbrev Vector := ℤ → ℤ → Bool
def asInt (x : Bool) : ℤ := if x then 1 else 0
theorem bool_bounds (x : Bool) : 0 ≤ asInt x ∧ asInt x ≤ 1 := by cases x <;> decide

namespace Block
variable (b : Block) (v : Vector) {j a z ℓ : ℤ}

def w := b.B+b.A*b.C
def col (a z : ℤ) := (z-a*(2*b.C+1))/2
def real (a r : ℤ) := 1 ≤ a ∧ a ≤ b.A ∧ 1 ≤ r ∧ r ≤ b.B
instance (a r : ℤ) : Decidable (b.real a r) := by unfold real; infer_instance

def get (x : Vector) (a z : ℤ) :=
  if b.real a (b.col a z) then asInt (x a (b.col a z)) else 0

def row (j : ℤ) := 1 ≤ j ∧ j ≤ b.C
def group (ℓ : ℤ) := 1 ≤ ℓ ∧ ℓ ≤ b.w

def data (hj : b.row j) (hl : b.group ℓ) : Data where
  C := b.C
  A := b.A
  w := b.w
  j := j
  ell := ℓ
  M h := b.get (b.M h)
  V := b.get v
  ja := hj.1
  jb := hj.2
  Ap := b.ap
  ea := hl.1
  eb := hl.2
  mb := by intro h a z; unfold get; split <;> [exact bool_bounds _; exact ⟨le_refl 0, zero_le_one⟩]
  vb := by intro a z; unfold get; split <;> [exact bool_bounds _; exact ⟨le_refl 0, zero_le_one⟩]

def target (j : ℤ) := (b.A+1)*(8*(b.C+1-j)*(b.C+1-j)) +
    (8*j+4)*(2*b.w+(b.A+1)*(2*b.C+1)+b.A+2)-2*j*b.A+b.A+2
end Block
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Band/Script.lean` -/
section
namespace RangeLIS.Lower.Whole
abbrev Writes := List (ℕ × ℤ)

namespace Block
def zeros : Vector := fun _ _ => false
end Block
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Band/Square.lean` -/
section
namespace RangeLIS.Lower.Whole
abbrev Input := ℤ → Bool
abbrev Matrix := ℤ → Input
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Defs.lean` -/
section
namespace RangeLIS.Lower.Whole
open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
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

/-- `U(N) ≤ N^(a + o(1))` up to a constant factor: for every `a' > a` there is `c` with
`U(N) ≤ c·N^a'` for all `N ≥ 1`. -/
def Rate (U : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ a' : ℝ, a < a' → ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ a'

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

/-- A list of assignments as operations. -/
def writeOps (ws : Writes) : List WOp := ws.map (fun w => WOp.assign w.1 w.2)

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
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Marker.lean` -/
section
namespace RangeLIS.Lower.Whole
open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
/-- For each position (from `i` on) at which `xs` and `ys` differ: the position and the entry of
`zs`. -/
def changes : ℕ → List ℤ → List ℤ → List ℤ → Writes
  | i, x :: xs, y :: ys, z :: zs =>
    if x = y then changes (i + 1) xs ys zs else (i, z) :: changes (i + 1) xs ys zs
  | _, _, _, _ => []

namespace Block
variable (b : Block) (v v' : Vector) {j k ℓ : ℤ}

/-- The array for the vector `v`, row `j` and line `ℓ` (empty for numbers out of range). -/
def at' (v : Vector) (j ℓ : ℤ) : List ℤ :=
  if h : (1 ≤ j ∧ j ≤ b.C) ∧ (1 ≤ ℓ ∧ ℓ ≤ b.w) then (b.data v (j := j) (ℓ := ℓ) h.1 h.2).array
  else []

/-- The vector of ones. -/
def full : Vector := fun _ _ => true

/-- All real candidates, for the vector `v`. -/
def setVec (v : Vector) : Writes :=
  changes 0 (b.at' zeros b.C b.w) (b.at' full b.C b.w) (b.at' v b.C b.w)

/-- Both end lists, from row `j` to row `k`. -/
def setRow (j k : ℤ) : Writes := changes 0 (b.at' zeros j 1) (b.at' zeros k 1) (b.at' zeros k 1)

/-- The marker, for the line `ℓ`. -/
def setLine (ℓ : ℤ) : Writes := changes 0 (b.at' zeros 1 1) (b.at' zeros 1 b.w) (b.at' zeros 1 ℓ)
end Block
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Parity.lean` -/
section
namespace RangeLIS.Lower.Whole
open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
/-- The operations for row `i + 1`: move the end lists from the row before (from the last row if
`i = 0`), then for each line write the marker and read the length. -/
def Block.rowOps (b : Block) (i : ℕ) : List WOp :=
  writeOps (b.setRow (if i = 0 then b.C else i) (i + 1)) ++
    (List.range b.w.toNat).flatMap (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])

/-- **The program with a marker**; only the parity of a length is used. -/
def parProg : Prog where
  init b := b.at' Block.zeros b.C b.w
  ops b v := writeOps (b.setVec v) ++ (List.range b.C.toNat).flatMap b.rowOps
  mod l := l % 2
  read b ans := (List.range b.C.toNat).map (fun i =>
    ((ans.drop (i * b.w.toNat)).take b.w.toNat).any
      (fun r => decide ((r : ℤ) ≠ b.target (i + 1) % 2)))
  sz c b := 2200 * c ^ 3 * b
  nA c b := 332 * c * b
  nR c b := c * (b + c * c)

/-- The deterministic algorithm with the program `parProg`. -/
def parityAlg (kb x y H : ℕ) (D : WLStruct) : OMvAlg :=
  tiled kb (sizes x y H) (detTile kb parProg D)
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/LowerWhole/Auto.lean` -/
section
namespace RangeLIS.Lower.Whole
open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
/-- A structure that returns a number after every assignment. -/
structure AutoStruct where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  build : List ℤ → State × ℕ
  /-- `A[p] := y`: (answer for the new array, next state) and cost -/
  assign : State → ℕ → ℤ → (ℕ × State) × ℕ

/-- Run a list of assignments `(position, value)`: the answers and the total cost. -/
def AutoStruct.exec (D : AutoStruct) : D.State → Writes → List ℕ × ℕ
  | _, [] => ([], 0)
  | s, (p, y) :: ws =>
    let r := D.assign s p y
    let t := D.exec r.1.2 ws
    (r.1.1 :: t.1, r.2 + t.2)

/-- The right lengths: `lis` of the whole array after each assignment. -/
def lengthsA : List ℤ → Writes → List ℕ
  | _, [] => []
  | a, (p, y) :: ws => lis (a.set p y) :: lengthsA (a.set p y) ws

/-- Every assignment is inside an array of length `N` and has a value in `{1, …, 2N}`. -/
def SmallWrites (N : ℕ) (ws : Writes) : Prop := ∀ p y, (p, y) ∈ ws → p < N ∧ SmallVal N y

/-- All answers are right up to `f` (non-empty arrays, values in `{1, …, 2N}`). -/
def AutoStruct.CorrectUpTo (D : AutoStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    (D.exec (D.build a).1 ws).1.map f = (lengthsA a ws).map f

/-- Preprocessing and `t` assignments with their answers cost at most `KP·N^cP + t·U(N)`. -/
def AutoStruct.CostA (D : AutoStruct) (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    ((D.build a).2 : ℝ) + ((D.exec (D.build a).1 ws).2 : ℝ) ≤
      KP * (a.length : ℝ) ^ cP + ws.length * U a.length

/-- As a structure with separate reports. -/
def AutoStruct.toW (D : AutoStruct) : WLStruct where
  State := ℕ × D.State
  build a :=
    let b := D.build a
    let r := D.assign b.1 0 (a.headD 1)
    (r.1, b.2 + r.2)
  assign s p y := D.assign s.2 p y
  report s := ((s.1, s), 0)
end RangeLIS.Lower.Whole
end

/-! ## From `RangeLIS/Headline/WholeLower.lean` -/
section
namespace RangeLIS.Headline
open RangeLIS.Lower.Infer RangeLIS.Lower.Whole
theorem WholeLowerDet_reduction (kb : ℕ) (D : AutoStruct) (hD : D.CorrectUpTo (· % 2))
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.CostA cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (parityAlg kb x y H D.toW) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (parityAlg kb x y H D.toW) := by
  sorry
end RangeLIS.Headline
end
