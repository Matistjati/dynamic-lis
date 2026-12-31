import RangeLIS.PaperText.ULowGood
import RangeLIS.PaperText.LFinal

/-!
# The low rectangles with free sizes and the small piece of the text

`lowText`: the program `lowU` with `smallT = pieceT innerT`, the small piece of `lem:piece` (a section of an earlier version of the text, a section of an earlier version of the text, and the legs of a layer as in `lem:general`).  **`lowText_good`**: its contract.  Nothing generic is left open: for every number of operations `n^a` and every error `n^(-c)` there are `K`, `e`,
and then the contract holds for every run, every `n` and every `S` with `n^(3/7) ≤ S ≤ n`.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf.Frame (TermOps)

/-- A low rectangle of the outer partition, all programs from the text. -/
def lowText : TermOps := lowU smallT

theorem lowText_good (a c : ℕ) : ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) lowText Inv .low K e := low_part smallT_good a c

end RangeLIS.PaperText.Below.Trade
