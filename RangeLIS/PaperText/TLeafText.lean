import RangeLIS.PaperText.TLeafGood
import RangeLIS.PaperText.QParts
import RangeLIS.PaperText.IText
import RangeLIS.PaperText.PGood

/-!
# The leaves of the theorem with a free number `S`, with the programs of the text

**`leafText`**: `leafQ` with the structures of `lem:general` of the text (`innerT`: the short transfers are one strip, the legs have the side `legsT`) and with the selector of `lem:pick` (`pickT`).  It is one program: it does not know `a`, `c`, `K`, `e`.
**`leafText_good : KindGood leafText .leaf`**: no hypothesis is left.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (TermOps)

/-- **The leaves**: an inner partition with `P = V = S`, short transfers, legs, and one selector for each sampled layer; built again after `S` events of its own. -/
def leafText : TermOps := leafQ innerT pickT

/-- **They keep the contract of a leaf**: build `Õ(m+S)`, an event in the leaf `Õ(S)` on average, a query `Õ(R⁴ + √(n/S))`. -/
theorem leafText_good : KindGood leafText .leaf := fun a c => leafQ_good innerT_is.2.2 (pickT_good.2 _) a c

end RangeLIS.PaperText.Below.Trade
