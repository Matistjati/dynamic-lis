module

public import RangeLIS.LowerWhole.MasksDefs

/-!
# Counting the hits in a row of the paid construction

The masked reduction uses only the empty and isolated cases. Here are all four
inequalities from the proof of Remark 11.4 of paper 1, including the case of several hits per list.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Block

variable (b : Block) (v : Vector) (j : ℤ)

/-- All hitting columns. -/
def hits : Finset (ℤ × ℤ) :=
  ((ints 1 b.A).toFinset ×ˢ (ints 1 b.B).toFinset).filter
    (fun p => b.M j p.1 p.2 && v p.1 p.2)

/-- Hitting columns on line `ℓ`. -/
def hitsOn (ℓ : ℤ) := (b.hits v j).filter (fun p => ℓ = p.2 + p.1 * j)

/-- Maximum number of hits on a line. -/
def mostHits := (ints 1 b.w).toFinset.sup (fun ℓ => (b.hitsOn v j ℓ).card)

/-- With `s` hits, maximum occupancy `f` and `u` occupied lists, the gain
over the empty answer `G_j` is bounded below by `f` and above by `u`. -/
def PaidScore (hj : b.row j) : Prop :=
  let s := (b.hits v j).card
  let f := b.mostHits v j
  let u := ((b.hits v j).image Prod.fst).card
  let g := (lis (b.queryArray v hj) : ℤ) - (b.target j - 1)
  (if 0 < s then 1 else 0) ≤ f ∧ (f : ℤ) ≤ g ∧ g ≤ u ∧ u ≤ s

end Block
end RangeLIS.Lower.Whole
