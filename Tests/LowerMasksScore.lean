module

public import RangeLIS.LowerWhole.MasksScoreDefs
public import Tests.LowerMasks
public meta import RangeLIS.LowerWhole.MasksScoreDefs
public meta import Tests.LowerMasks

/-!
# Paid score tests

Count columns, lines and lists separately. In particular two hits may lie
on different lines or share a single line, and they may also share one list.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Masks

def stats (n : ℕ) :=
  let v := vecOf 2 n
  let S := collision.hits v 1
  (S.card, collision.mostHits v 1, (S.image Prod.fst).card,
    (fast (collision.queryArray v collision.first) : ℤ) - (collision.target 1 - 1))

def within (n : ℕ) :=
  let (s, f, u, g) := stats n
  decide ((if 0 < s then 1 else 0) ≤ f ∧ (f : ℤ) ≤ g ∧ g ≤ u ∧ u ≤ s)

set_option linter.hashCommand false

#guard (List.range 16).all within
#guard stats 0 == (0, 0, 0, 0)
#guard stats 1 == (1, 1, 1, 1)
#guard stats 3 == (2, 1, 1, 1)
#guard stats 6 == (2, 2, 2, 2)
#guard stats 15 == (4, 2, 2, 2)
-- Counting all hits as gain fails, as does counting at most one hit per row.
#guard stats 3 != (2, 1, 1, 2)
#guard stats 6 != (2, 2, 2, 1)
#guard (collision.hitsOn (vecOf 2 6) 1 3).card == 2
#guard (collision.hitsOn (vecOf 2 6) 1 2).card != 2

end Masks
end RangeLIS.Lower.Whole
