import RangeLIS.Machine.RamMainBelow
import RangeLIS.Machine.BelowJoin

/-!
# The third theorem on the word RAM, without hypotheses

`Ram.belowHalfLIS`: `Ram.belowHalfLIS_of` (`RamMainBelow.lean`) needs the conditions of the three programs of the machine with pairs (`SafeStmt`: every number fits into a word, and functions are called only where they are defined).
`BelowJoin.lean` proves them (`safe_stmt`).

`Third.explicit safe_stmt` says more: the program and `k` depend on `a` and `c` only, every large word size is good, and `C` is a constant times `W`.

What the theorem does NOT say: how large `W`, `C` and `k` are; the comment of `Ram.BelowHalfLIS` (`RamStatementBelow.lean`) has the rest.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

/-- **The third theorem on the word RAM**, without hypotheses. -/
theorem belowHalfLIS : BelowHalfLIS := belowHalfLIS_of Machine.BelowJoin.safe_stmt

end RangeLIS.Ram
