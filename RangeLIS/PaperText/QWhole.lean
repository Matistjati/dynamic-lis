import RangeLIS.PaperText.QLow
import RangeLIS.PaperText.TLeafText
import RangeLIS.PaperText.VHighText

/-!
# The whole theorem for free `S`, no hypothesis

**`tradeText K e a c S`**: the whole program: the file of the text, the leaves `leafText`, the low rectangles `lowText`, the high rectangles `highText`, in the frame `indexQ`.  The program is given the number `S`.

* **`trade_all`**: for every given `S` with `2 ≤ S ≤ n`, `n³ ≤ S⁷`: an assignment `Õ(S)` amortised, a query `Õ((n/S²)⁴ + √(n/S))` in the worst case (`TradeText`); with `S = ⌈n^a⌉`, `3/7 ≤ a ≤ 1`: assignments `Õ(n^a)`, queries `Õ(n^b)`, `b = max{4-8a, (1-a)/2}` (`TradePowers`); and `thm:below` for `S = ⌈n^(4/9)⌉` (`BelowGiven`).
* **`trade_half`**: the case `a = 1/2`, where the outer partition is one leaf: assignments `Õ(n^(1/2))`, queries `Õ(n^(1/4))`.
* `trade_high`: the same for any high rectangles with their contract.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (TermOps)
open RangeLIS.PaperText.Below.TextFile (serviceT)

theorem trade_high {high : TermOps} (h : KindGood high .high) {B : ℝ} (hB : 1 ≤ B) :
    let P := textQ serviceT leafText lowText high; let W := StoresTQ (epochQ leafText lowText high)
    TradeText P W B ∧ TradePowers P W B ∧ BelowGiven P W (fun n => ⌈(n : ℝ) ^ (4 / 9 : ℝ)⌉₊) B :=
  trade_open leafText_good h hB

/-- **The whole program**, for a given `S`: `K`, `e` are the limits, `n^a` the number of operations, `n^(-c)` the error. -/
def tradeText (K e a c S : ℕ) : Service (List Bool) := textQ serviceT leafText lowText highText K e a c S

/-- What the program has in memory. -/
abbrev TradeStores := StoresTQ (epochQ leafText lowText highText)

/-- **The theorem**, for every policy, on every tape for the times and the memory, with probability at least `1 - n^(-c)` for the answers. -/
theorem trade_all {B : ℝ} (hB : 1 ≤ B) : TradeText tradeText TradeStores B ∧ TradePowers tradeText TradeStores B ∧ BelowGiven tradeText TradeStores (fun n => ⌈(n : ℝ) ^ (4 / 9 : ℝ)⌉₊) B :=
  trade_high highText_good hB

/-- **Assignments `Õ(n^(1/2))`, queries `Õ(n^(1/4))`.** -/
theorem trade_half {B : ℝ} (hB : 1 ≤ B) : AtPower tradeText TradeStores B (1 / 2) (1 / 2) (1 / 4) := half (trade_all hB).2.1

end RangeLIS.PaperText.Below.Trade
