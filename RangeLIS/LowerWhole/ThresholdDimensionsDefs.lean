module

public import RangeLIS.LowerWhole.ThresholdSize
public import RangeLIS.LowerWhole.MasksDefs

/-!
# Exact array sizes at the threshold exponents

Check the leading term in the paper for the marker array, and account for every
extra position of the threshold array. Count twice the size to avoid integer division.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

/-- Two ends, marker and sentinel, all segments, and all candidates including padding. -/
def Data.twiceSize (d : Data) :=
  4 * d.Z * (8 * d.C + 4) + 4 + 2 * (d.A + 1) * d.Z * (8 * d.C ^ 2 + 24 * d.C) +
    d.A * (2 * d.w + (d.C - 1) * (d.A + 1))

namespace Block

def twiceN (d : ℤ) := 96 * d ^ 5 + 432 * d ^ 4 + 693 * d ^ 3 + 400 * d ^ 2 + 127 * d + 20

def keySize (d : ℤ) := 48 * d ^ 3 + 54 * d ^ 2 + 49 * d + 23

/-- For `A=C=d, B=d²`, the paid array omits the marker. The fixed threshold adds a prefix,
a tail and a sentinel to the marker array. The marker size is `48 d⁵ + O(d⁴)`. -/
def FamilySizes (b : Block) : Prop :=
  let n := ((parProg.init b).length : ℤ)
  let m := ((maskProg.init b).length : ℤ)
  let k := (b.level : ℤ)
  let t := ((thresholdProg.init b).length : ℤ)
  2 * n = twiceN b.C ∧ m + 1 = n ∧ k = keySize b.C ∧ t = n + 2 * k - 1 ∧
    48 * b.C ^ 5 ≤ n ∧ n ≤ 48 * b.C ^ 5 + 836 * b.C ^ 4

end Block
end RangeLIS.Lower.Whole
