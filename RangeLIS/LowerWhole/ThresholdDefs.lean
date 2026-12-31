module

public import RangeLIS.LowerWhole.Auto

/-!
# One threshold supplied at preprocessing

The structure receives a single `K`. We assume correctness and expected cost only on streams
whose lengths, including the initial one and all intermediate ones, belong to `{K-1,K}`.
Only assignments produce answers.

Our version of the construction uses an increasing tail of `H_C - H_j` active cells followed
by copies of a new final sentinel. The threshold is `H_C + 1`. A higher prefix guarantees the
lower bound. To move between two configurations we first replace the changing cells by the
sentinel and then install their new values. This also handles partially written vectors.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

/-- All lengths including the initial one lie in the two-element promise. -/
def TwoLengths (K : ℕ) (a : List ℤ) (ws : Writes) : Prop :=
  1 ≤ K ∧ K ≤ a.length ∧ ∀ l ∈ lis a :: lengthsA a ws, l = K - 1 ∨ l = K

/-- The bit returned after an assignment. -/
def indicatorK (K l : ℕ) : ℕ := if K ≤ l then 1 else 0

/-- The threshold is the first argument of `build`. The bound and seed have the same meaning
as for `RAutoStruct`. -/
structure RThreshold where
  State : Type
  Coin : ℕ → Type
  coinFin : ∀ h, Fintype (Coin h)
  coinNe : ∀ h, Nonempty (Coin h)
  build : ℕ → (h : ℕ) → Coin h → List ℤ → State × ℕ
  assign : State → ℕ → ℤ → (ℕ × State) × ℕ

attribute [instance] RThreshold.coinFin RThreshold.coinNe

namespace RThreshold

def inst (D : RThreshold) (K h : ℕ) (ω : D.Coin h) : AutoStruct :=
  ⟨D.State, D.build K h ω, D.assign⟩

/-- Per-answer success on every fixed promised stream. -/
def RCorrect (D : RThreshold) : Prop :=
  ∀ (K h : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    a.length ≤ h → ws.length ≤ h → SmallWrites a.length ws → ∀ j < ws.length,
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst K h ω).exec (D.build K h ω a).1 ws).1[j]? =
        ((lengthsA a ws)[j]?).map (indicatorK K))

/-- The cost bound also needs to hold only under the promise. -/
def RCost (D : RThreshold) (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (K h : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    a.length ≤ h → ws.length ≤ h → SmallWrites a.length ws →
    ex (fun ω : D.Coin h => ((D.build K h ω a).2 : ℝ) +
      (((D.inst K h ω).exec (D.build K h ω a).1 ws).2 : ℝ)) ≤
        KP * (a.length : ℝ) ^ cP + ws.length * U a.length

/-- Read the threshold from the first value of the high prefix ending at `2N`. -/
def key (a : List ℤ) : ℕ := (2 * (a.length : ℤ) + 2 - a.headD 1).toNat

/-- Recover a length from a bit on the promise. Keep the same threshold throughout. -/
def decode (D : RThreshold) : RAutoStruct where
  State := ℕ × D.State
  Coin := D.Coin
  coinFin := D.coinFin
  coinNe := D.coinNe
  build h ω a :=
    let K := key a
    let r := D.build K h ω a
    ((K, r.1), r.2)
  assign s p y :=
    let r := D.assign s.2 p y
    ((if r.1.1 = 1 then s.1 else s.1 - 1, (s.1, r.1.2)), r.2)

end RThreshold

namespace Block

variable (b : Block)

/-- The prefix and the space for the tail each have this length. -/
def height := (b.target b.C).toNat

def level := b.height + 1
def ceilingVal := b.base.cap + b.height + 1
def totalN := b.height + (b.at' zeros b.C b.w).length + b.height + 1

/-- The high prefix cannot be followed by any other entry. -/
def guardRun :=
  let lo := 2 * (b.totalN : ℤ) - b.height + 1
  (List.range b.height).map (fun i : ℕ => lo + i)

/-- The first `H_C - H_j` positions are active. -/
def tailRun (j : ℤ) := (List.range b.height).map (fun i : ℕ =>
  if i < b.height - (b.target j).toNat then b.base.cap + i + 1 else b.ceilingVal)

def middle (v : Vector) (j ℓ : ℤ) := b.at' v j ℓ ++ b.tailRun j

def protectedArr (v : Vector) (j ℓ : ℤ) :=
  b.guardRun ++ (b.middle v j ℓ ++ [b.ceilingVal])

/-- First clear all the listed positions, then write the desired values. Indices in `ws`
start just after the high prefix. -/
def switch (ws : Writes) : Writes :=
  ws.map (fun p => (b.height + p.1, b.ceilingVal)) ++
  ws.map (fun p => (b.height + p.1, p.2))

def writeVector (v : Vector) := b.switch (b.setVec v)
def writeLine (ℓ : ℤ) := b.switch (b.setLine ℓ)

/-- Only ends and the active part of the tail change when moving to a new row. -/
def rowEdits (j k : ℤ) :=
  b.setRow j k ++ (changes (b.at' zeros b.C b.w).length (b.tailRun j) (b.tailRun k) (b.tailRun k))

def thresholdRow (i : ℕ) : List WOp :=
  writeOps (b.switch (b.rowEdits (if i = 0 then b.C else i) (i + 1))) ++
    (List.range b.w.toNat).flatMap (fun l : ℕ => writeOps (b.writeLine (l + 1)) ++ [WOp.report])

end Block

/-- The reports here read the cached answers to the last assignments. -/
def thresholdProg : Prog where
  init b := b.protectedArr Block.zeros b.C b.w
  ops b v := writeOps (b.writeVector v) ++ (List.range b.C.toNat).flatMap b.thresholdRow
  mod := id
  read b ans := (List.range b.C.toNat).map (fun i =>
    ((ans.drop (i * b.w.toNat)).take b.w.toNat).any (fun r => decide (r < b.level)))
  sz c b := 5000 * c ^ 3 * b
  nA c b := 2000 * c * b
  nR c b := c * (b + c * c)

/-- Threshold reduction, with the initial self-assignment of `RAutoStruct.toRW`. -/
def rthresholdAlg (kb x y H : ℕ) (D : RThreshold) (cP : ℕ) (KP cU a : ℚ) : ROMvAlg :=
  rprogAlg kb x y H thresholdProg D.decode.toRW cP KP cU a a

end RangeLIS.Lower.Whole
