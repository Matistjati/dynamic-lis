import RangeLIS.Machine.BelowFileStep
import RangeLIS.Machine.BelowRoomNum

/-!
# The conditions of the file, 3: in the setting of the theorem

`assign_wide`: the conditions of the file in one assignment, from `Wide σ K e a c G n B` with any `G ≥ 8`.

`wide_small`: every number up to `100 (n + 1)` fits (for the building of the file).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowFile

open RangeLIS.BelowHalf
open BelowRoom (Wide lt_bits bits_pos)
open Final (bits)

variable {σ : Setting} {K e a c G n B : ℕ}

/-- Numbers up to `100 (n + 1)` fit. -/
theorem wide_small (w : Wide σ K e a c G n B) (hG : 8 ≤ G) (m : ℕ) (hm : m ≤ 100 * (n + 1)) : σ.fits m = true := by
  have b := bits_pos n B
  have l := lt_bits n B
  have h : 128 * 2 ^ bits n B ≤ 2 ^ (G * bits n B) := by
    calc 128 * 2 ^ bits n B = 2 ^ (7 + bits n B) := by rw [pow_add]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by have := Nat.mul_le_mul_right (bits n B) hG; omega)
  have := w.big
  have := w.slow.lim
  have := Nat.le_mul_of_pos_right σ.lim (show 0 < 2 ^ (8 * 2) by positivity)
  refine σ.small _ ?_
  rw [Int.natAbs_natCast]
  omega

/-- **The file in one assignment.** -/
theorem assign_wide {A : List ℤ} (w : Wide σ K e a c G A.length B) (hG : 8 ≤ G) (hA : 1 ≤ A.length) {F : File} (hF : FileInv A F) (x : ℕ) (v : ℤ) : C.RangeLIS.BelowHalf.assignS.Safe σ F x v :=
  assign_file_safe (wide_small w hG) hA (by omega) hF x v

end RangeLIS.Machine.BelowFile
