module

public import RangeLIS.Lower.GJ

/-!
# L1 (`2a + b ≥ 1`): the reduction through the rectangular GJ embedding

A part of a larger file of the development: only what the theorems and tests of this project use, `gjData`, `gjGadget`,
`l1_size`.
-/

@[expose] public section

namespace RangeLIS.Lower

/-- The rectangular GJ embedding as a gadget for `A` (`C` rows = queries, `R` columns =
vector entries), with cell width `W = 3C+3`. -/
def gjData (R C : ℕ) (A : ℕ → ℕ → Bool) : GadgetData where
  arr := gjArr R C (3 * C + 3) A
  ql := gjQL R C (3 * C + 3) A
  qr := gjQR R C (3 * C + 3) A
  K := gjK R C
  tpos := gjBPos R C (3 * C + 3) A
  tval := gjBVal R C (3 * C + 3)

/-- The embedding is a gadget (needs `0 < R`). -/
def gjGadget (R C : ℕ) (A : ℕ → ℕ → Bool) (hR : 0 < R) : Gadget C R A where
  toGadgetData := gjData R C A
  formula := fun v j hj => gj_embedding R C (3 * C + 3) A v hR (by omega) j hj
  toggle := fun v i b hi => gj_toggle R C (3 * C + 3) A v i b hi
  tpos_lt := fun v i hi => gj_tpos_lt R C (3 * C + 3) A v i hi
  ext := fun v v' h => gj_ext R C (3 * C + 3) A v v' h

/-- **L1, size**: `2N ≤ 4C + 4R + 9·RC(C+1) + 2·RC`. -/
theorem l1_size (R C : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) :
    2 * (gjArr R C (3 * C + 3) A v).length ≤
      4 * C + 4 * R + 9 * (R * (C * (C + 1))) + 2 * (R * C) := by
  have h := gj_length R C (3 * C + 3) A v
  have h' := ones_le R C A
  omega

end RangeLIS.Lower
