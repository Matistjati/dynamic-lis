module

public import RangeLIS.LowerWhole.TapesCut
public import Tests.LowerVacuity
public meta import RangeLIS.LowerWhole.TapesCut
public meta import Tests.LowerVacuity

/-!
# Tests for lazy random bits

Wait for the first true bit on every request. On completion recompute the required bit
in the last declared step. The example is used to test the hypotheses, including
arbitrarily long runs at the same array size.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

def targetBit (K l : ℕ) := if K = 0 then l % 2 else indicatorK K l

def update (a : List ℤ) : WOp → List ℤ
  | WOp.report => a
  | WOp.assign p y => a.set p y

def geometric : Machine where
  State := ℕ × List ℤ
  Work := ℕ × List ℤ
  start K a := (K, a)
  request s o := (s.1, update s.2 o)
  tick q b := if b then .inr (decide (targetBit q.1 (fast q.2) = 1), q) else .inl q

namespace Tests

def a : List ℤ := [1, 2]
def ws : Writes := [(1, 1), (1, 2)]
def ops := [WOp.report, WOp.assign 1 1, WOp.report, WOp.report]

def quick : Bits (fuel 1 0 4) := fun _ => true
def stuck : Bits (fuel 1 0 4) := fun _ => false
def oneLate : Coin 1 0 4 := (quick, stuck, quick)
def twoLate : Coin 1 0 4 := (stuck, quick, stuck)

def autoRun (w : Coin 1 0 4) :=
  let D := geometric.auto 1 0
  ((D.inst 4 w).exec (D.build 4 w a).1 ws).1

def paidRun (w : Coin 1 0 4) :=
  let D := geometric.paid 1 0
  ((D.inst 4 w).exec (D.build 4 w a).1 ops).2.1

def fixedRun (w : Coin 1 0 4) (K : ℕ) :=
  let D := geometric.fixed 1 0
  ((D.inst K 4 w).exec (D.build K 4 w a).1 ws).1

set_option linter.hashCommand false

#guard fuel 1 0 4 == 25
#guard geometric.trace 0 a true (writeOps ws) [false, true, true, false, true] == ([1, 0], 5)
#guard geometric.trace 0 a true (writeOps ws) [true] != ([1, 0], 1)
#guard geometric.trace 0 a false ops [true, true, false, true, true] == ([0, 1, 0], 5)
#guard geometric.trace 0 a false ops [true, true, false, true, true, true] == ([0, 1, 1], 6)
#guard geometric.trace3 0 a true (writeOps ws) oneLate == ([1, 0], 34)
#guard autoRun oneLate == [1, 0]
#guard autoRun twoLate != [1, 0]
#guard paidRun oneLate == [0, 1, 1]
#guard paidRun twoLate != [0, 1, 1]
#guard fixedRun oneLate 2 == [0, 1]
#guard fixedRun oneLate 1 != [0, 1]
#guard fixedRun twoLate 2 != [0, 1]
#guard majority3 1 0 1 == 1
#guard majority3 0 1 0 != 1
-- The wrong rule resets the tape for each request. It would reuse the first true bit.
#guard (geometric.trace 0 a true (writeOps ws) [true, false, false]).1 != [1, 0]

end Tests
end Tapes
end RangeLIS.Lower.Whole
