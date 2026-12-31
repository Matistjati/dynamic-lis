module

public import RangeLIS.LowerWhole.ThresholdSize

/-!
# The paper's edit count for the marker array

The lower bounds can afford a rewrite of every real candidate. To check the sharper
count in the paper, keep the previous vector and update only changed cells. The row
and marker operations are exactly those in `parProg`. This is a separate script on the
same array. The headline algorithms do not rely on skipping unchanged bits.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

variable (b : Block) (v₀ v : Vector)

/-- Hamming distance on the `A × B` real vector bits. -/
def ham : ℕ := ((ints 1 b.A).map (fun i =>
  (ints 1 b.B).countP (fun r => decide (v₀ i r ≠ v i r)))).sum

def delta : Writes :=
  changes 0 (b.at' v₀ b.C b.w) (b.at' v b.C b.w) (b.at' v b.C b.w)

def paperOps : List WOp :=
  writeOps (b.delta v₀ v) ++ (List.range b.C.toNat).flatMap b.rowOps

/-- Preprocessing is separate. This counts all assignments made for one new vector. -/
def PaperCount : Prop :=
  (nAssign (b.paperOps v₀ v) : ℤ) =
    b.ham v₀ v + 4 * b.bins * ((8 * b.C + 4) - (8 * 1 + 4)) + b.C * b.w

/-- The scripts end in the same state and issue exactly the same report requests. -/
def SameSweep : Prop :=
  let s := b.at' v₀ b.C b.w
  WholeOps s.length (b.paperOps v₀ v) ∧
  after s (b.paperOps v₀ v) = b.at' v b.C b.w ∧
  lengths s (b.paperOps v₀ v) = lengths s (parProg.ops b v)

end Block
end RangeLIS.Lower.Whole
