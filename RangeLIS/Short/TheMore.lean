import RangeLIS.Short.ThePieces
import RangeLIS.Short.ShortMoreCells
import RangeLIS.Short.ShortListsAbove

/-!
# Short proof, assembly: the other theorems of the paper for the one closed program

cor:third, thm:above-third, arrays with empty positions, lists (cor:lists, cor:growth), and thm:main in elementary words.  thm:one-level (`one_level`) needs no hypothesis.
-/

set_option autoImplicit false

namespace RangeLIS.Short

theorem the_third : ThirdShort theOuter := short_third thePieces_ok
theorem the_above : AboveShort theOuter := short_above thePieces_ok
theorem the_cells : CellsShort theOuter := short_cells thePieces_ok
/-- **thm:main in elementary words**: `short_plain` for `thePieces`. -/
theorem the_plain : type_of% (short_plain thePieces_ok) := short_plain thePieces_ok
/-- **cor:lists** for thm:main. -/
theorem the_lists : ListsShort theOuter := short_lists thePieces_ok
/-- **cor:lists** for cor:third. -/
theorem the_third_lists : ThirdListsShort theOuter := short_third_lists thePieces_ok
/-- **cor:lists** for thm:above-third. -/
theorem the_above_lists : AboveListsShort theOuter := short_above_lists thePieces_ok
/-- **cor:growth**. -/
theorem the_grow : GrowShort theOuter := short_grow thePieces_ok

end RangeLIS.Short
