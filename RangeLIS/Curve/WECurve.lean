import RangeLIS.Curve.WERoot
import RangeLIS.Curve.USLentIs

/-!
# The whole curve: the final theorem

**Paper:** a statement of the longer text (`thm:main`), `cor:third`, `thm:above-third`.

`curve : Curve theStep`: the four theorems of the paper about all exponents, for the explicit program `theStep`, without a hypothesis.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.Curve.Ind.Comp (Curve theStep curve_of)

/-- **The theorem for the whole curve.** -/
theorem curve : Ind.Comp.Curve theStep := curve_of fun _ => Quest.lent_layer_is

/-- **The curve**: for all real `0 < a ≤ 1`, `ε > 0`, `B ≥ 1`. -/
theorem curve_text : Top.CurveText theStep := curve.text

/-- **The case `a = 1/3`**: each query in `n^(1/3+ε)`, the first `m` assignments in `n^(1+ε) + m n^(1/3)` together. -/
theorem curve_third : Top.CurveThird theStep := curve.third

/-- **The curve for arrays with empty cells.** -/
theorem curve_cells : Top.CurveCells theStep := curve.cells

/-- **Above one third only powers of the logarithm are lost.** -/
theorem curve_above : Above.AboveText theStep := curve.above

end RangeLIS.Curve
