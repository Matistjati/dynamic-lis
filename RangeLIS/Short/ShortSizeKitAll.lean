import RangeLIS.Short.ShortSizeAll
import RangeLIS.Short.ShortSizeKitLeg
import RangeLIS.Short.ShortSizeKitLow

/-!
# Short proof, sizes of the numbers in the desks, 8: the whole curve with the numbers of the kits

**Paper:** thm:main with `sec:limits`, "The size of the numbers".

`the_sized_kits`: `the_sized_units` with `KitNum` for the desks of the leg calculations and `LowNum` for those of the low calculations.  What the two do not say (stored functions, numbers during one operation, the number of items of a group) is in the heads of `ShortSizeKitNum`, `ShortSizeKitLow`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

/-- **thm:main with the sizes of the numbers in all units and in both kits.** -/
theorem the_sized_kits : CurveSized theOuter (rootLive thePieces (unitsNum thePieces KitNum LowNum)) := the_sized_units legKit_sized lowKit_sized

end RangeLIS.Short
