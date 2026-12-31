module

public import Tests.LowerMasks
public import Tests.LowerThreshold
public meta import Tests.LowerMasks
public meta import Tests.LowerThreshold

/-!
# Clocks, bookkeeping and the promise at the smallest tile

Three voters, exactly one faulty. Tight budgets must keep all copies alive. On exhaustion
a dead voter contributes no candidate and bookkeeping continues. The tests detect a full scan
per write, a smaller budget or a clock that restarts on each request.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace ClockTests

def z := sizes 1 2 3 1
def B := tileBlock 1 z (fun _ _ => true) 0 0
def paidScript := maskProg.ops B (vecOf 1 1)
def fixedScript := thresholdProg.ops B (vecOf 1 0)

def charge (P : Prog) (D : RWLStruct) (h : ℕ) (s : Fin 3 → D.Coin h) (v : Vector)
    (pre cap : ℕ) :=
  let T := randTile 1 P D h 3 s (fun _ => pre) (fun _ _ _ => cap)
  let r := T.pre B
  let t := T.step r.1 v
  (t.1.1, r.2, t.2)

def forK := charge thresholdProg thresholdBit.decode.toRW
  (horizonW thresholdProg z 1) (id : Fin 3 → Fin 3) (vecOf 1 0)

def forMask := charge maskProg paidBit (horizonW lenProg z 1) (id : Fin 3 → Fin 3) (vecOf 1 1)

def N := (maskProg.init B).length
def L := (thresholdProg.init B).length

/-- Cost mutant. Add one whole-array pass after each write. -/
def rescan (D : RWLStruct) (n : ℕ) : RWLStruct :=
  { D with assign := fun s i y =>
      let r := D.assign s i y
      (r.1, r.2 + n) }

def slowK := charge thresholdProg (rescan thresholdBit.decode.toRW L)
  (horizonW thresholdProg z 1) (id : Fin 3 → Fin 3) (vecOf 1 0) (L + 1)

def slowMask := charge maskProg (rescan paidBit N)
  (horizonW lenProg z 1) (id : Fin 3 → Fin 3) (vecOf 1 1) N

set_option linter.hashCommand false

#guard RThreshold.key (thresholdProg.init B) == B.level
#guard N + 1 + 2 * B.height + 1 == L
#guard N ≤ horizonW lenProg z 1
#guard L ≤ horizonW thresholdProg z 1
#guard nAssign paidScript == 4 && nReport paidScript == 1
#guard nAssign fixedScript == 6 && nReport fixedScript == 2
#guard (asg₀ (thresholdProg.init B) fixedScript).length == 7
#guard (asg₀ (thresholdProg.init B) fixedScript).length ≤ horizonW thresholdProg z 1 + 1

-- The build includes the mandatory first assignment. The six other writes cost six.
#guard forK (L + 1) 6 == ([false], 3 * (L + 1) + 3 * (L + 1)^2, 45)
#guard (forK L 6).1 != [false]
#guard (forK (L + 1) 5).1 != [false]
#guard (forK (L + 1) 5).2.2 == 42
#guard (forK L 6).2.2 == 27
#guard (slowK 6).1 != [false]
#guard (slowK (6 * (L + 1))).1 == [false]
#guard (slowK (6 * (L + 1))).2.2 == 45 + 18 * L
-- The paid script charges both sentinel writes and the report.
#guard forMask N 5 == ([true], 3 * N + 3 * (N + 1)^2, 33)
#guard (forMask (N - 1) 5).1 != [true]
#guard (forMask N 3).1 != [true]
#guard (forMask N 3).2.2 == 27
#guard (slowMask 5).1 != [true]
#guard (slowMask (5 + 4 * N)).1 == [true]
#guard (slowMask (5 + 4 * N)).2.2 == 33 + 12 * N

end ClockTests
end RangeLIS.Lower.Whole
