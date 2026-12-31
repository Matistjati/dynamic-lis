module

public import RangeLIS.Lower.BandA
public import RangeLIS.Lower.MinBDefs

/-!
# L2 (`a + 2b ≥ 1`): the reduction through the band gadget and through the min gadget

A part of a larger file of the development: only what the theorems and tests of this project use, `bandData`,
`bandGadget`, `minData`, `l2_size_band`.
-/

@[expose] public section

namespace RangeLIS.Lower

/-- The band gadget's data (the reference split, `W = 3R+1`). -/
def bandData (R C : ℕ) (M : ℕ → ℕ → Bool) : GadgetData where
  arr := bandArr R C (3 * R + 1) (bandLb C M) (bandRb C M)
  ql := bandQL R C (3 * R + 1) (bandLb C M)
  qr := bandQR R C (3 * R + 1) (bandLb C M) (bandRb C M)
  K := bandK R C
  tpos := bandTPos R C (3 * R + 1) (bandLb C M)
  tval := bandTVal C (3 * R + 1)

/-- The band gadget is a gadget for `M` (needs `0 < R`). -/
def bandGadget (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 0 < R) : Gadget C R M where
  toGadgetData := bandData R C M
  formula := fun v j hj =>
    band_formula R C (3 * R + 1) M _ _ (bandSplit_script R C M) v hR (le_refl _) j hj
  toggle := fun v i b hi => band_toggle R C (3 * R + 1) _ _ v i b hi
  tpos_lt := fun v i hi => band_tpos_lt R C (3 * R + 1) _ _ v i hi
  ext := fun v v' h => band_ext R C (3 * R + 1) _ _ v v' h

/-- The min gadget's data (`S = 3·min(Q,T)+1`; `Q` rows = queries, `T` columns = toggles). -/
def minData (Q T : ℕ) (M : ℕ → ℕ → Bool) : GadgetData where
  arr := minArr Q T (3 * min Q T + 1) M
  ql := minQL Q T (3 * min Q T + 1) M
  qr := minQR Q T (3 * min Q T + 1) M
  K := minK Q T
  tpos := minTPos Q T (3 * min Q T + 1) M
  tval := minTVal Q (3 * min Q T + 1)

/-- **L2, size, band gadget**: `N ≤ C·R·(3R+4) + 3R`. (No hypothesis on `C`: for `C = 0`
the array is the `2R` centre cells. The exact `band_length` needs `0 < C`.) -/
theorem l2_size_band (R C : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) :
    (bandArr R C (3 * R + 1) (bandLb C M) (bandRb C M) v).length ≤
      C * R * (3 * R + 4) + 3 * R := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simp only [bandArr, bandVals, bandLeft, List.length_map, List.length_append,
      Band.length_bandMid, List.range_zero, List.reverse_nil, List.flatMap_nil,
      List.length_nil]
    omega
  rw [band_length R C (3 * R + 1) M _ _ (bandSplit_script R C M) v hC]
  have := sum_map_le_const (List.range R) (fun i => (M 0 i).toNat) 1 (fun i => toNat_le_one _)
  simp only [List.length_range, Nat.mul_one] at this
  omega

end RangeLIS.Lower
