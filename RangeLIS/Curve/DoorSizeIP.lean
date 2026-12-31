import RangeLIS.Curve.DoorSizeFind
import RangeLIS.Curve.KSizeHighMain
import RangeLIS.Curve.KSizeLowParts

/-!
# The size of the stored numbers, part 28: all parts together

**Paper:** `sec:formal`, "The size of the numbers".

`allIn`: the record of the predicates of all parts: `HighIn` (large high cells), `crossIn` (low crossings), `tookIn` with `VersIn` (openings), `FindIn` (searches), `VersIn` and `BlockIn` (what a parent tells and reads).
**`parts_in`**: `PartsIn`, for every depth `B`, without a hypothesis.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.Curve.Ind

/-- **All predicates.** -/
def allIn : InnerIn := lowFields ⟨fun Q M c => High.HighIn Q M c, fun _ _ _ => True, fun _ _ => True, FindIn, fun _ _ => True, fun _ _ => True⟩

/-- **Every part of the interface holds.** -/
theorem parts_in (B : ℕ) : PartsIn B allIn where
  high := High.high_sized B allIn fun _ _ _ h => h
  low := (part_two B _).1
  opens := (part_two B _).2.1
  find := find_sized B fun _ _ h => h
  capture := (part_two B _).2.2

end RangeLIS.Curve.Size
