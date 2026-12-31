import RangeLIS.PaperText.QWhole
import RangeLIS.PaperText.QLeafText
import RangeLIS.PaperText.PSizeHighText
import RangeLIS.PaperText.ULowSized
import RangeLIS.PaperText.USizeMain

/-!
# The sizes of all stored numbers of the whole program `tradeText`

"All stored numbers are integers with absolute value at most `n^{O(1)}`" (the word RAM of the text has words of `O(log n)` bits), for free `S`, for the program itself.

* **`trade_sized`**: there is one `b` such that for every `K e a c S`, every array and `S` with `2 ≤ S ≤ n`, `n³ ≤ S⁷`, every policy, **every tape**, after any number of operations and after every single event of the next assignment, every number that the state of `tradeText K e a c S` stores is at most `(n+2)^b`, and the limits and the credit at most `2^9 K lg^e n · n`.
  The list of the numbers is `stateQ` (`USizeGoal.lean`): file, parameters, copy of the slots, partition, and for each term `leafN rowWords` (leaf), `lowWords` (low), `highWords` (high).

The four parts are `goalSized` (`USizeMain.lean`), `leafText_sized` (`QLeafText.lean`), `lowText_sized` (`ULowSized.lean`), `highText_sized` (`PSizeHighText.lean`).  Numbers that occur only inside of one operation are not in the list.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade

/-- **All stored numbers of the whole program are small.** -/
theorem trade_sized : ∃ b, StoredSmall leafText lowText highText (leafN rowWords) lowWords highWords b ∧ StoredSmallEvents leafText lowText highText (leafN rowWords) lowWords highWords b :=
  goalSized leafText lowText highText (leafN rowWords) lowWords highWords 37 37 37 leafText_sized lowText_sized highText_sized

/-- The same, with the name of the program. -/
theorem tradeText_small : ∃ b : ℕ, ∀ (K e a c S : ℕ) (A : List ℤ), Fit A.length S → ∀ (bits : List Bool) (π : BelowHalf.Policy), π.Valid A.length → ∀ s : ℕ,
    let r := (tradeText K e a c S).reach π s ((tradeText K e a c S).start bits A).val []
    stateQ (leafN rowWords) lowWords highWords (((A.length : ℤ) + 2) ^ b) (2 ^ 9 * (K * PivotAlg.lg A.length ^ e * A.length)) r.1 := by
  obtain ⟨b, h, -⟩ := trade_sized
  exact ⟨b, fun K e a c S A fit bits π hπ s => (h K e a c S A fit bits π hπ s).1⟩

end RangeLIS.PaperText.Below.Trade
