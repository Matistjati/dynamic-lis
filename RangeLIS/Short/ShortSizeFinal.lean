import RangeLIS.Short.ShortSizeAll
import RangeLIS.Short.ShortSizeKitLeg
import RangeLIS.Short.ShortSizeKitLow
import RangeLIS.Short.ShortSizeUniform

/-!
# Short proof, sizes 29: the final theorem

**Paper:** thm:main on a word RAM, with `sec:limits`, "The size of the numbers".

**`the_sized_uniform`**: `the_curve_uniform` for the same program `theCurve N`, together with the sizes of the numbers that it computes at the start, of the file and the frame, and of all units of all levels with what the kits keep (`allNum`).  No hypothesis.
-/

set_option autoImplicit false

namespace RangeLIS.Short

/-- **What is said about the state of the outermost program** (thm:main, `a ≤ 1/2`): the units of all levels (`towerNum`), leg kits (`KitNum`), low kits (`LowNum`), records of the questions. -/
abbrev allNum : OuterProp theOuter := rootLive thePieces (unitsNum thePieces KitNum LowNum)

/-- **thm:main with all sizes, for the one program `theCurve N`.**  What one step is: see `theCurve`; `L n` and `bins n` are logarithms and powers that count as one step wherever they are used (`COST_MODEL.md`, "The programs for the whole curve", last point). -/
theorem the_sized_uniform : CurveUniformSized theOuter allNum :=
  uniform_sized_of (outer_claims (Pieces.ok thePieces_ok)) (root_sized thePieces_ok (units_run (P := thePieces) thePieces_ok.asked legKit_sized lowKit_sized))

/-- It contains `the_curve_uniform`. -/
theorem the_sized_uniform_curve : CurveUniform theOuter := the_sized_uniform.uniform

end RangeLIS.Short
