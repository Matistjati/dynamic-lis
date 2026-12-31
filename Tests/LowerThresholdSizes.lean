module

public import RangeLIS.LowerWhole.ThresholdDimensionsDefs
public import Tests.LowerVacuity
public meta import RangeLIS.LowerWhole.ThresholdDimensionsDefs
public meta import Tests.LowerVacuity

/-!
# Size checks on the actual arrays

Vary the matrix and use both endpoints of the scale check. Dropping the padding
or the last sentinel changes the count.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Dimensions

def unit := blockOf 1 1 1 1 (by decide)
def pair := blockOf 2 2 4 0x9b41 (by decide)
def triple := blockOf 3 3 9 0x7fea (by decide)

def measure (b : Block) :=
  ((parProg.init b).length, (maskProg.init b).length, b.level, (thresholdProg.init b).length)

def validate (b : Block) :=
  let (n, m, k, t) := measure b
  let d := b.C
  2 * (n : ℤ) == Block.twiceN d && b.base.twiceSize == Block.twiceN d &&
    m + 1 == n && (k : ℤ) == Block.keySize d && t == n + 2 * k - 1 &&
    decide (48 * d ^ 5 ≤ n ∧ (n : ℤ) ≤ 48 * d ^ 5 + 836 * d ^ 4)

set_option linter.hashCommand false

#guard measure unit == (884, 883, 174, 1231)
#guard measure pair == (8701, 8700, 721, 10142)
#guard measure triple == (40516, 40515, 1952, 44419)
#guard [unit, pair, triple, blockOf 2 2 4 0 (by decide)].all validate
#guard measure unit != (883, 882, 174, 1230)
#guard (thresholdProg.init pair).length != 8701 + 2 * 720
#guard (Block.twiceN 1 : ℤ) > 2 * (48 + 835)

end Dimensions
end RangeLIS.Lower.Whole
