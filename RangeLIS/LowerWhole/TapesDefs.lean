module

public import RangeLIS.LowerWhole.MasksDefs
public import RangeLIS.LowerWhole.ThresholdDefs

/-!
# Online structures with an unbounded supply of fair bits

One tick consumes one independent bit and one declared step. A deterministic step may
ignore its bit. The structure sees only the current request and the bits read so far.
It has no horizon input. A computation may take arbitrarily many ticks and may diverge
on individual tapes.

Use uniform prefixes of length `m` to define the guarantees. Expected time at most `E`
means that every truncated expectation is at most `E`. A successful prefix certifies the
answer by completing the whole fixed stream with a bit to spare. The spare bit makes
completion detectable just from cost. The event increases with `m`, and the mass of
completions with a given answer in the limit must be at least two thirds. Finite expected
time makes noncompletion a null event. See `TapesPrefix` and `TapesLimits`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Reply (S : Type) := (ℕ × S) × ℕ
abbrev Result := List ℕ × ℕ

/-- The parameter of `start` is the fixed threshold, or zero for parity.
`tick` returns the next internal configuration or completes the current request. The
bit at the end of preprocessing or a silent assignment is ignored. -/
structure Machine where
  State : Type
  Work : Type
  start : ℕ → List ℤ → Work
  request : State → WOp → Work
  tick : Work → Bool → Work ⊕ (Bool × State)

/-- Automatic replies include every write. Paid replies include only explicit reports. -/
def emits (automatic : Bool) : WOp → Bool
  | WOp.assign _ _ => automatic
  | WOp.report => true

def play {S : Type} (act : S → WOp → Reply S) (automatic : Bool) :
    S → List WOp → Result
  | _, [] => ([], 0)
  | s, o :: os =>
    let r := act s o
    let l := play act automatic r.1.2 os
    (if emits automatic o then r.1.1 :: l.1 else l.1, r.2 + l.2)

def run {S : Type} (pre : Reply S) (act : S → WOp → Reply S) (automatic : Bool)
    (ops : List WOp) : Result :=
  let l := play act automatic pre.1.2 ops
  (l.1, pre.2 + l.2)

/-- The reference construction finishes strictly before the end of this prefix and answer `j` is correct. -/
def Cert (f : List Bool → Result) (j r : ℕ) (u : List Bool) : Prop :=
  (f u).2 < u.length ∧ (f u).1[j]? = some r

/-- Per-answer success, as a lower bound on the supremum of finite cylinder masses. -/
def Answers (f : List Bool → Result) (out : List ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < out.length), ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
    2 / 3 - ε ≤ pr (fun w : Bits m => Cert f j out[j] (List.ofFn w))

/-- Uniform upper bound on the expectations of time truncated at each natural number. -/
def Expected (f : List Bool → Result) (E : ℝ) : Prop :=
  ∀ m : ℕ, ex (fun w : Bits m => ((f (List.ofFn w)).2 : ℝ)) ≤ E

namespace Machine

variable (D : Machine)

/-- After timeout the state is `none`. Otherwise it includes the unused bits. -/
abbrev Live := Option (D.State × List Bool)

def simulate : D.Work → List Bool → Reply D.Live
  | _, [] => ((0, none), 0)
  | q, b :: u =>
    match D.tick q b with
    | .inr (y, s) => ((y.toNat, some (s, u)), 1)
    | .inl q' =>
      let r := simulate q' u
      (r.1, r.2 + 1)

def next : D.Live → WOp → Reply D.Live
  | none, _ => ((0, none), 0)
  | some (s, u), o => D.simulate (D.request s o) u

/-- Read exactly as many bits as the computation needs, or stop when the prefix ends.
For automatic reports we use only `writeOps` streams. -/
def trace (K : ℕ) (a : List ℤ) (automatic : Bool) (ops : List WOp) (u : List Bool) : Result :=
  run (D.simulate (D.start K a) u) D.next automatic ops

def AutoCorrect : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    Answers (D.trace 0 a true (writeOps ws)) ((lengthsA a ws).map (· % 2))

def AutoCost (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    Expected (D.trace 0 a true (writeOps ws))
      (KP * (a.length : ℝ) ^ cP + ws.length * U a.length)

def PaidCorrect : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    Answers (D.trace 0 a false ops) ((lengths a ops).map (· % 2))

def PaidCost (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    Expected (D.trace 0 a false ops)
      (KP * (a.length : ℝ) ^ cP + nAssign ops * U a.length + nReport ops * Q a.length)

def FixedCorrect : Prop :=
  ∀ (K : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    SmallWrites a.length ws →
      Answers (D.trace K a true (writeOps ws)) ((lengthsA a ws).map (indicatorK K))

def FixedCost (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (K : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    SmallWrites a.length ws →
      Expected (D.trace K a true (writeOps ws))
        (KP * (a.length : ℝ) ^ cP + ws.length * U a.length)

end Machine

end Tapes
end RangeLIS.Lower.Whole
