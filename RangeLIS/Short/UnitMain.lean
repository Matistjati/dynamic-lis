import RangeLIS.Short.UnitGroup
import RangeLIS.Short.UnitPaper
import RangeLIS.Short.UnitCostMain

/-!
# Short proof, units, part 27: **the group satisfies its contract**
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

/-- **Track H.** -/
theorem group_ok : GroupOk groupOf := group_ok_of (q := costκ) fun _ _ _ _ _ _ _ R => group_cost R

end RangeLIS.Short.Clock
