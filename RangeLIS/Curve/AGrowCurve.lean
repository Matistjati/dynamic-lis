import RangeLIS.Curve.WECurve
import RangeLIS.Curve.AAboveLists

/-!
# Lists for the whole curve: the final theorems

**Paper:** `cor:lists`, `cor:growth`.

§19 of paper 2 for the explicit program `theStep`, without a hypothesis.

| text | theorem |
|---|---|
| cor:lists for thm:main | `curve_lists` |
| cor:lists for cor:third | `third_lists` |
| cor:lists for thm:above-third | `above_lists` |
| cor:growth | `curve_grow` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.Curve.Ind.Comp (theStep)

/-- **Lists of at most `n` places, for the whole curve.** -/
theorem curve_lists : Top.CurveLists theStep := Top.curve_lists curve_text

/-- **Lists of at most `n` places, each query in `n^(1/3+ε)`, the first `m` updates in `n^(1+ε) + m n^(1/3)` together.** -/
theorem third_lists : Top.ThirdLists theStep := Top.third_lists curve_text

/-- **Lists of at most `n` places above one third**: only powers of the logarithm are lost. -/
theorem above_lists : Above.AboveLists theStep := Above.above_lists curve_above

/-- **Lists of any length, for the whole curve.** -/
theorem curve_grow : Top.CurveGrow theStep := Top.curve_grow curve_text

end RangeLIS.Curve
