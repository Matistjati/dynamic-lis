module

public import RangeLIS.LowerFinal.RDefs
public import RangeLIS.LowerWhole.Defs

/-!
# The OMv lower bound for whole-array LIS: model and algorithm (randomised part)

Trusted surface. Deterministic part: `Defs.lean` (read it first). Probability by counting (`pr`,
`ex`), `ROMvAlg`, `ROMvCorrect`, `ROMvFast`, `ROMvConj`, `majority`, `copiesHalf`: as in
`RangeLIS/LowerRand/Defs.lean` (read its header). Budgets `budPreQ`, `budRunQ`:
`RangeLIS/LowerFinal/RDefs.lean`.

## The structure and the hypotheses (read this)

`RWLStruct`: as `RRLStruct`, with `report` (the length for the whole array) as the only question.
The coins are a uniform element of the finite non-empty type `Coin h`, drawn once, before `build`;
`h` is a promised bound for the length of the array and the number of operations, and a
structure may ignore it. For every `h`, every non-empty array `a` of length `N ≤ h` with values in
`{1, …, 2N}` and every sequence `ops` of at most `h` operations with `WholeOps N ops`, both fixed
before the coins are drawn (oblivious sequences):
* `RCorrectW`: each report is right with probability at least `2/3` (`RCorrectUpTo f`: right up
  to `f`);
* `RCostW cP KP U Q`: the expected cost of preprocessing and `ops` together is at most
  `KP·N^cP + t_u·U(N) + t_q·Q(N)` for `t_u` assignments and `t_q` reports.

## The algorithm

* `randTile kb P D h k ω Bpre Brun`: one tile with `k` copies of `D`, coins `ω i`. A copy whose
  build costs more than `Bpre N` is dead (charged `Bpre N`). Only live copies proceed through the
  common script. At each report a value after applying `P.mod` wins if it has a strict majority
  of **all** `k` copies. Dead copies cast no vote. Without a winner the answer is zero.
* `rwholeAlg kb x y H D cP KP cU a b`: at dimension `n`, `2·copiesHalf n` copies in every tile, with
  the **same** coins in all tiles. Budgets: `budPreQ = ⌈24·KP·N^cP⌉` for preprocessing, and for all
  `n` vectors together the same plus
  `budRunQ = ⌈24·((N + n·nA)·cU·⌈N^a⌉ + (N + n·nR)·cU·⌈N^b⌉)⌉`. Computable for computable `D`.

## Charges

Items 5 and 6 explain charges 1 and 2 of `Defs.lean`, now assessed per copy.

5. The copies: each pays its own declared cost, at most `Bpre N` for the build and at most the
   budget for all vectors together. An operation that would exceed the budget is interrupted
   and charged the remaining steps. Equality succeeds, including at build time. `cutW` compares
   after the operation. An implementation counts steps as they are made and interrupts the copy
   before its first excess step. The counter adds a constant factor to the steps of the copy.
6. For each operation and copy `kb`, also when the copy is dead: the flag, and the answer in the
   majority vote, which takes `O(k)` for `k` answers (Boyer–Moore; `majority` as written counts
   again for each candidate).
7. The coins have **no charge of their own**. The seed is one uniform element of
   `Fin k → Coin h`. An implementation draws the random bits of a copy when the structure asks for
   them, which is a step of the structure, and keeps them, since all tiles use the same seed. A
   fixed number of fair bits gives a uniform element only if the number of outcomes is a power
   of 2. Drawing the seed is by reading.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand

/-- A randomised dynamic structure for the LIS of the whole array. -/
structure RWLStruct where
  /-- the states -/
  State : Type
  /-- the coin outcomes for size bound `h` -/
  Coin : ℕ → Type
  /-- finitely many -/
  coinFin : ∀ h, Fintype (Coin h)
  /-- at least one -/
  coinNe : ∀ h, Nonempty (Coin h)
  /-- preprocessing with size bound `h` and coins `ω`: initial state and cost -/
  build : (h : ℕ) → Coin h → List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- the length for the whole array: (answer, next state) and cost -/
  report : State → (ℕ × State) × ℕ

attribute [instance] RWLStruct.coinFin RWLStruct.coinNe

/-- The deterministic structure for size bound `h` and coins `ω`. -/
def RWLStruct.inst (D : RWLStruct) (h : ℕ) (ω : D.Coin h) : WLStruct :=
  ⟨D.State, D.build h ω, D.assign, D.report⟩

/-- Each report of a fixed sequence is right up to `f` with probability at least `2/3`. -/
def RWLStruct.RCorrectUpTo (D : RWLStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    WholeOps a.length ops → ∀ j, j < nReport ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      (((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]?).map f =
        ((lengths a ops)[j]?).map f)

/-- **Correct**: each report of a fixed sequence is right with probability at least `2/3`. -/
def RWLStruct.RCorrectW (D : RWLStruct) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    WholeOps a.length ops → ∀ j, j < nReport ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]? = (lengths a ops)[j]?)

/-- **Amortised expected cost**: preprocessing and a fixed sequence with `t_u` assignments and `t_q`
reports together cost at most `KP·N^cP + t_u·U(N) + t_q·Q(N)` in expectation. -/
def RWLStruct.RCostW (D : RWLStruct) (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    WholeOps a.length ops →
    ex (fun ω : D.Coin h => ((D.build h ω a).2 : ℝ) +
        (((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.2 : ℝ)) ≤
      KP * (a.length : ℝ) ^ cP + nAssign ops * U a.length + nReport ops * Q a.length

/-! ### The algorithm -/

/-- Run `ops` on a copy (state, or `none` if dead; steps spent so far) with budget `B`:
new copy, answers (`none` from a dead copy), charged cost. -/
def cutW (D : RWLStruct) (B : ℕ) : Option D.State → ℕ → List WOp →
    (Option D.State × ℕ) × List (Option ℕ) × ℕ
  | none, sp, ops => ((none, sp), List.replicate (nReport ops) none, 0)
  | some s, sp, [] => ((some s, sp), [], 0)
  | some s, sp, WOp.assign p y :: ops =>
    let r := D.assign s p y
    if sp + r.2 ≤ B then
      let t := cutW D B (some r.1) (sp + r.2) ops
      (t.1, t.2.1, r.2 + t.2.2)
    else ((none, sp), List.replicate (nReport ops) none, B - sp)
  | some s, sp, WOp.report :: ops =>
    let q := D.report s
    if sp + q.2 ≤ B then
      let t := cutW D B (some q.1.2) (sp + q.2) ops
      (t.1, some q.1.1 :: t.2.1, q.2 + t.2.2)
    else ((none, sp), List.replicate (nReport ops + 1) none, B - sp)

/-- State of `randTile`. -/
structure Copies (D : RWLStruct) (k : ℕ) where
  /-- the tile -/
  b : Block
  /-- the budget of a copy for all vectors -/
  bud : ℕ
  /-- the copies: state (`none` if dead) and steps spent -/
  cps : Fin k → Option D.State × ℕ

/-- One tile with `k` copies of `D` (size bound `h`, coins `ω`), preprocessing budget `Bpre N` and
budget `Brun N nA nR` for all vectors. -/
def randTile (kb : ℕ) (P : Prog) (D : RWLStruct) (h k : ℕ) (ω : Fin k → D.Coin h)
    (Bpre : ℕ → ℕ) (Brun : ℕ → ℕ → ℕ → ℕ) : TileAlg where
  State := Copies D k
  pre b :=
    let arr := P.init b
    let s := fun i : Fin k => D.build h (ω i) arr
    (⟨b, Brun arr.length (P.nA b.C.toNat b.B.toNat) (P.nR b.C.toNat b.B.toNat),
        fun i => (if (s i).2 ≤ Bpre arr.length then some (s i).1 else none, 0)⟩,
      (∑ i, min (s i).2 (Bpre arr.length)) + kb * k * (arr.length + 1) ^ 2)
  step st v :=
    let ops := P.ops st.b v
    let e := fun i : Fin k => cutW D st.bud (st.cps i).1 (st.cps i).2 ops
    let ans := (List.range (nReport ops)).map (fun j =>
      majority ((List.finRange k).map (fun i => ((e i).2.1.getD j none).map P.mod)))
    ((P.read st.b ans, ⟨st.b, st.bud, fun i => (e i).1⟩),
      (∑ i, (e i).2.2) + kb * k * (ops.length + 1))

/-- The size bound for the coins at dimension `n`: a bound for the length of an array plus one for
the number of operations in a tile. -/
def horizonW (P : Prog) (z : Sizes) (n : ℕ) : ℕ :=
  P.sz z.c z.b + n * (P.nA z.c z.b + P.nR z.c z.b)

/-- The randomised algorithm for a program `P`. -/
def rprogAlg (kb x y H : ℕ) (P : Prog) (D : RWLStruct) (cP : ℕ) (KP cU a b : ℚ) : ROMvAlg where
  Seed n := Fin (2 * copiesHalf n) → D.Coin (horizonW P (sizes x y H n) n)
  seedFin _ := inferInstance
  seedNe _ := inferInstance
  alg n ω := tiled kb (sizes x y H)
    (randTile kb P D (horizonW P (sizes x y H n) n) (2 * copiesHalf n) ω (budPreQ cP KP)
      (fun N A R => budPreQ cP KP N + budRunQ cU a b n N A R))

/-- **The randomised OMv algorithm** made from a randomised structure for the whole array. -/
def rwholeAlg (kb x y H : ℕ) (D : RWLStruct) (cP : ℕ) (KP cU a b : ℚ) : ROMvAlg :=
  rprogAlg kb x y H lenProg D cP KP cU a b

end RangeLIS.Lower.Whole
