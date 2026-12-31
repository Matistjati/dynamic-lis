import RangeLIS.Curve.UFFrMain
import RangeLIS.Curve.CInvM

/-!
# `FramePart` from the contracts and `LogsPart`

**Paper:** `lem:regions`.

The invariant `LivesPart` is proved (`lives_part`, CInvM).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

variable {T : Tools} {B : ℕ}

/-- **T4 and D2 for the composition**; only `LogsPart` is left besides the contracts of the owners. -/
theorem frame_part (hM : LogsPart B T) (hl : LogOk B T.log) (hc : CutOk B T.cut) (hs : SmallOk B T.small) (hh : HighOk B T.high) (ho : LowOk B T.low) : FramePart B (compose T B) (sense T B) :=
  frame_from (lives_part hl hc hs) hM hl hc hs hh ho

end RangeLIS.Curve.Ind.Comp
