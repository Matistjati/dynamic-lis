module

public import RangeLIS.LowerWhole.ThresholdDefs
public import Tests.LowerVacuityParity
public meta import RangeLIS.LowerWhole.ThresholdDefs
public meta import Tests.LowerVacuityParity

/-!
# Tests for the threshold promise

The bit structure gives a deliberately wrong answer on one seed out of three. Check the
prefix, the threshold, the two attained lengths, the output and the order of writes.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

/-- Keep the array and the supplied threshold. Flip all bits on seed zero. -/
def thresholdBit : RThreshold where
  State := Fin 3 × ℕ × List ℤ
  Coin _ := Fin 3
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build K _ ω a := ((ω, K, a), a.length)
  assign s p y :=
    let a := s.2.2.set p y
    let l := indicatorK s.2.1 (fast a)
    ((if s.1 = 0 then 1 - l else l, (s.1, s.2.1, a)), 1)

namespace ThresholdTests

def twoRows := blockOf 2 1 1 3 (by decide)
def oneRow := blockOf 1 1 1 1 (by decide)

def trace : List ℤ → Writes → List ℕ
  | _, [] => []
  | a, (p, y) :: ws => fast (a.set p y) :: trace (a.set p y) ws

def smallTrace : List ℕ :=
  let b := oneRow
  let a := thresholdProg.init b
  fast a :: trace a (asg₀ a (thresholdProg.all b [vecOf 1 1, vecOf 1 0]))

def testTile (b : Block) (ω : Fin 3) : Bool :=
  let vs := [vecOf 1 0, vecOf 1 1, vecOf 1 0]
  let h := (thresholdProg.init b).length + (thresholdProg.all b vs).length + 1
  let T := detTile 1 thresholdProg (thresholdBit.decode.inst h ω).toW
  (T.runFrom (T.pre b).1 vs).1 == vs.map (direct b)

/-- A bad move advances the ends before reducing the tail. -/
def wrongAdvance (b : Block) :=
  fill (b.protectedArr Block.zeros 1 b.w) ((b.setRow 1 2).map (fun p => (b.height + p.1, p.2)))

set_option linter.hashCommand false

#guard RThreshold.key (thresholdProg.init twoRows) == twoRows.level
#guard RThreshold.key (thresholdProg.init oneRow) == oneRow.level
#guard oneRow.level == 174
#guard smallTrace.all (fun l => l == 173 || l == 174)
#guard smallTrace.contains 173 && smallTrace.contains 174
#guard !smallTrace.all (fun l => l == 174 || l == 175)
#guard fast (twoRows.protectedArr Block.zeros 1 twoRows.w) == twoRows.level
#guard fast (twoRows.protectedArr (vecOf 1 1) 2 3) + 1 == twoRows.level
#guard fast (wrongAdvance twoRows) > twoRows.level
#guard tileOk thresholdProg 2 1 1 3 [1, 0] (by decide)
#guard testTile oneRow 1
#guard !testTile oneRow 0

end ThresholdTests
end RangeLIS.Lower.Whole
