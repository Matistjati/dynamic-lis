module

public import RangeLIS.LowerWhole.ThresholdHammingDefs
public import Tests.LowerVacuity
public meta import RangeLIS.LowerWhole.ThresholdHammingDefs
public meta import Tests.LowerVacuity

/-!
# Tests of exact edit counts

A repeated vector saves all candidate writes, a complement saves none. The larger example
also checks the reset and both lists of end slots.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace HammingTests

def unit := blockOf 1 1 1 1 (by decide)
def wide := blockOf 2 2 4 0x9b41 (by decide)

def check (x y : ℕ) :=
  let v₀ := vecOf 4 x
  let v := vecOf 4 y
  let s := wide.at' v₀ wide.C wide.w
  let p := wide.paperOps v₀ v
  let o := parProg.ops wide v
  after s p == wide.at' v wide.C wide.w && nReport p == 16 &&
    p.length == o.length - 8 + wide.ham v₀ v

set_option linter.hashCommand false

#guard unit.ham Block.zeros Block.zeros == 0
#guard nAssign (unit.paperOps Block.zeros Block.zeros) == 2
#guard nAssign (unit.paperOps Block.zeros Block.full) == 3
#guard nAssign (parProg.ops unit Block.zeros) != 2
#guard wide.ham (vecOf 4 0x81) (vecOf 4 0x93) == 2
#guard wide.ham (vecOf 4 0x81) (vecOf 4 0x7e) == 8
#guard (wide.delta (vecOf 4 0x81) (vecOf 4 0x93)).length == 2
#guard (wide.setRow 2 1).length == 2 * 31 * 8
#guard nAssign (wide.paperOps Block.zeros Block.zeros) == 4 * 31 * 8 + 16
#guard nAssign (wide.paperOps Block.zeros Block.full) != 2 * 31 * 8 + 16 + 8
#guard check 0x81 0x93 && check 0x81 0x7e && check 0x93 0x93

end HammingTests
end RangeLIS.Lower.Whole
