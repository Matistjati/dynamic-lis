import RangeLIS.Machine.FinalSpace
import RangeLIS.Machine.FinalMainTime

/-!
# `Final.IntervalLIS` from the statement about memory

`IntervalLIS_of_space`: the first theorem of `Statement.lean`, with memory, **under the hypothesis `SpaceStmt`** (`FinalParts.lean`): between two operations at most `c · between L n E` pairs are in use.
The hypothesis is proved in `SpaceMain.lean`; the theorem without it is `Space.intervalLIS` in `SpaceFinal.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

/-- **The first theorem, from the statement about memory.** -/
theorem IntervalLIS_of_space (h : SpaceStmt) : Final.IntervalLIS := final_of_parts buildSafe assignSafe querySafe h

end RangeLIS.Machine.Top
