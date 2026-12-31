module

public import Tests.LowerTapes
public meta import Tests.LowerTapes

/-!
# Small OMv runs with timeouts

Use four unit tiles on the identity matrix and both basis vectors. Exercise the
three fair-bit adapters inside `randTile` with a single outer voter. One of its three
inner copies exhausts its tape in the build. The others finish every request in one
tick. Each later request therefore costs three including bookkeeping by the adapter.
Check both products with tight cumulative budgets, and also shorten each budget by one.

The paid case uses the lowest and highest cutoffs for rank one. Thus one mask keeps
nothing and the other keeps the entire vector. The separate collision tests in
`MasksTests` need an intermediate mask to get the right answer.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes.Square

def grid := sizes 1 2 3

def cap (P : Prog) := horizonW P (grid 2) 2

/-- 32 bounds the expected number of ticks for each of these small streams. -/
def sample (h : ℕ) : Coin 32 0 h := (fun _ => true, fun _ => false, fun _ => true)

def buildCost := fuel 32 0 0 + 3

def parity (budget : ℕ) :=
  let T := randTile 1 parProg (geometric.auto 32 0).toRW (cap parProg) 1
    (fun _ => sample (cap parProg + 1)) (fun _ => buildCost + 3) (fun _ _ _ => budget)
  tiled 1 grid T

def fixed (budget : ℕ) :=
  let T := randTile 1 thresholdProg (geometric.fixed 32 0).decode.toRW (cap thresholdProg) 1
    (fun _ => sample (cap thresholdProg + 1)) (fun _ => buildCost + 3) (fun _ _ _ => budget)
  tiled 1 grid T

def paid (budget : ℕ) :=
  let T := randTile 1 maskProg (geometric.paid 32 0) (cap maskProg) 1
    (fun _ => sample (cap maskProg)) (fun _ => buildCost) (fun _ _ _ => budget)
  let m := fun t : Bool => Masks.keep (n := 2) (fun _ => 1) (if t then Masks.bits 2 else 0)
  tiled 1 grid (Masks.bundle m T)

def outputs (A : OMvAlg) :=
  let M := fun i j => bitOf 9 (i * 2 + j)
  (A.runFrom (A.pre 2 M).1 [bitOf 1, bitOf 2]).1

def answers := [[true, false], [false, true]]

/-- Losing the last vote preserves the first output but spoils the second. -/
def wrongLast (A : OMvAlg) (v : Bool) :=
  let xs := outputs A
  xs != answers && xs == [[true, false], [v, v]]

set_option linter.hashCommand false

#guard buildCost == 772
#guard [1, 2].map (fun v => mv 2 (fun i j => bitOf 9 (i * 2 + j)) (bitOf v)) == answers
#guard outputs (parity 18) == answers
#guard outputs (fixed 36) == answers
#guard outputs (paid 30) == answers
#guard wrongLast (parity 17) true
#guard wrongLast (fixed 35) true
#guard wrongLast (paid 29) false

end Tapes.Square
end RangeLIS.Lower.Whole
