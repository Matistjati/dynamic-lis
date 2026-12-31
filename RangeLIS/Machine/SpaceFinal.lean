import RangeLIS.Machine.SpaceMain
import RangeLIS.Machine.FinalMainSpace

/-!
# The first theorem of `Statement.lean`: the main result of this folder

`intervalLIS : Final.IntervalLIS`: the assembly of `FinalMainSpace.lean` with `spacePart` for its hypothesis. What it does not say is in the headers of `FinalSpace.lean` and `SpaceMain.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Space

/-- **The deterministic range-LIS structure, as a program of the machine**: right answers, the time of every single operation, memory at every moment, and the size of the words. -/
theorem intervalLIS : Final.IntervalLIS := Top.IntervalLIS_of_space spacePart

end RangeLIS.Machine.Space
