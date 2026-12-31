import RangeLIS.Machine.FinalTime
import RangeLIS.Machine.SafeTop
import RangeLIS.Machine.SafeAskTop

/-!
# The deterministic range-LIS structure as a program of the machine of `Statement.lean`: TIME ONLY

`IntervalLIS_time : IntervalLISTime`, without hypotheses. **This is a theorem about time, correctness and word size. It says nothing about memory**: the number `(s + 1) N` in it bounds all pairs
of the whole run together (`FinalTime.lean`). The theorem with memory is `Space.intervalLIS` (`SpaceFinal.lean`). This one
uses none of the files `Space*.lean`.

What the certificates ask for is proved, and is not a hypothesis: the counted steps of every operation are below `lim` (`costs_lim`); all numbers in
the state, the array, the period, positions, `l`, `r` and values fit (`Big.fits_pos`, `Big.fits_value`, and `StateR`, which every operation keeps, in `run_ok`); the numbers inside the operations fit (`buildSafe`,
`assignSafe`, `querySafe`); and for every input that the statement allows there is a setting of the machine with words of `(1000 + 2 a) · bits` bits that has all this room (`setting_ok`; for all `n, B, E, s`: `big_exists`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

/-- **The time theorem.** There are two programs that keep an array of `n` cells: assignments take `n^(1 - α + ε)` and queries `n^(α + ε)` steps, times one factor `C · bits`, each single one, for all `a` and
`ε > 0`, every `α` in `[0, 1]`, every array, every adaptive policy and at most `n ^ a` operations on words of `(1000 + 2 a) · bits` bits, and all answers are right. **Nothing about memory.** -/
theorem IntervalLIS_time : IntervalLISTime := time_of_parts buildSafe assignSafe querySafe

end RangeLIS.Machine.Top
