import RangeLIS.PaperText.QParts
import RangeLIS.PaperText.ULowText

/-!
# The theorem when only the leaf and the high rectangles are open

`lowText` has its contract (`lowText_good`, `ULowText.lean`).  **`trade_open`**: for the file of the text and any leaf and any high rectangles with their contracts.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (TermOps)
open RangeLIS.PaperText.Below.TextFile (serviceT)

theorem lowText_kind : KindGood lowText .low := lowText_good

theorem trade_open {leaf high : TermOps} (h1 : KindGood leaf .leaf) (h3 : KindGood high .high) {B : ℝ} (hB : 1 ≤ B) :
    let P := textQ serviceT leaf lowText high; let W := StoresTQ (epochQ leaf lowText high)
    TradeText P W B ∧ TradePowers P W B ∧ BelowGiven P W (fun n => ⌈(n : ℝ) ^ (4 / 9 : ℝ)⌉₊) B :=
  trade_kinds textFileQ h1 lowText_kind h3 hB

end RangeLIS.PaperText.Below.Trade
