module

public import RangeLIS.LowerWhole.TapesDefs

/-!
# Finite-seed adapters for unbounded fair-bit tapes

Use one polynomial bound for all scripts of a given horizon, and three independent
uniform bit tapes. Stop each copy separately after `24 * bound + 1` ticks in total.
After timeout that copy keeps returning zero. The charge includes one extra step per
external request and one for the build. The bits may be read lazily from three cursors.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

abbrev Three (α : Type) := α × α × α

def majority3 {α : Type} [DecidableEq α] (x y z : α) := if x = y then x else z

/-- Combine three independent simulations, keeping each one's own state. -/
def vote3 {S : Type} (x y z : Reply S) : Reply (Three S) :=
  ((majority3 x.1.1 y.1.1 z.1.1, x.1.2, y.1.2, z.1.2), x.2 + y.2 + z.2 + 1)

/-- Time limit per copy, including the build. -/
def fuel (W d h : ℕ) := 24 * (W * (h + 1) ^ d) + 1

abbrev Coin (W d h : ℕ) := Three (Bits (fuel W d h))

namespace Machine

variable (D : Machine)

def open3 (K : ℕ) (a : List ℤ) {m : ℕ} (w : Three (Bits m)) : Reply (Three D.Live) :=
  let f := fun u => D.simulate (D.start K a) (List.ofFn u)
  vote3 (f w.1) (f w.2.1) (f w.2.2)

def ask3 (s : Three D.Live) (o : WOp) : Reply (Three D.Live) :=
  vote3 (D.next s.1 o) (D.next s.2.1 o) (D.next s.2.2 o)

def start3 (K : ℕ) (a : List ℤ) {m : ℕ} (w : Three (Bits m)) : Three D.Live × ℕ :=
  let r := D.open3 K a w
  (r.1.2, r.2)

def trace3 (K : ℕ) (a : List ℤ) (automatic : Bool) (ops : List WOp)
    {m : ℕ} (w : Three (Bits m)) :=
  run (D.open3 K a w) D.ask3 automatic ops

def auto (W d : ℕ) : RAutoStruct where
  State := Three D.Live
  Coin := Coin W d
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ w a := D.start3 0 a w
  assign s p y := D.ask3 s (.assign p y)

def paid (W d : ℕ) : RWLStruct where
  State := Three D.Live
  Coin := Coin W d
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ w a := D.start3 0 a w
  assign s p y :=
    let r := D.ask3 s (.assign p y)
    (r.1.2, r.2)
  report s := D.ask3 s .report

def fixed (W d : ℕ) : RThreshold where
  State := Three D.Live
  Coin := Coin W d
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build K _ w a := D.start3 K a w
  assign s p y := D.ask3 s (.assign p y)

end Machine

end Tapes
end RangeLIS.Lower.Whole
