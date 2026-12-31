module

public import RangeLIS.Basic

/-!
# Helpers for the proofs of Q7, Q7b, Q7c, Q7d (proof infrastructure)

A part of a larger file of the development: only what the theorems and tests of this project use, `exists_maxChain`.
-/

@[expose] public section

namespace RangeLIS.Basket

open RangeLIS

/-- Every range has a maximum chain. -/
theorem exists_maxChain (a : Arr) (l r : ℕ) :
    ∃ c, IsChain a l r c ∧ c.length = rangeLis a l r := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (vals (seg a l (r + 1)))
  obtain ⟨c, hcp, hcm, hcf⟩ := vals_to_positions hs
  refine ⟨c, ⟨fun i hi => ⟨(hcm i hi).1, by have := (hcm i hi).2.1; omega, (hcm i hi).2.2⟩,
    hcp.and (pairwise_vals_iff.1 (hcf ▸ hinc)) |>.imp fun h => ⟨h.1, h.2⟩⟩, ?_⟩
  rw [rangeLis, ← hlen, ← hcf, length_filterMap_get fun i hi => (hcm i hi).2.2]

end RangeLIS.Basket
