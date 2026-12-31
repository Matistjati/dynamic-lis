module

public import RangeLIS.LowerWhole.TapesBits
public import Tests.LowerTapes
public meta import RangeLIS.LowerWhole.TapesBits
public meta import Tests.LowerTapes

/-!
# Sampling checks

Little-endian ranks are independent of the three following tape segments.
Reusing a slice as two copies or reversing the rank bits changes the examples.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes.Tests

def draw := (Draw.many 2 (Draw.rank 3)).pair (Draw.triple 2)
def sample := draw.use
  ![true, true, false, false, false, true, true, false, false, true, true, true]

set_option linter.hashCommand false

#guard draw.size == 12
#guard sample.1 0 == 3 && sample.1 1 == 4
#guard sample.1 0 != 6
#guard List.ofFn sample.2.1 == [true, false]
#guard List.ofFn sample.2.2.1 == [false, true]
#guard List.ofFn sample.2.2.2 == [true, true]
#guard List.ofFn sample.2.1 != List.ofFn sample.2.2.1
#guard (Draw.masks 1).size == copiesHalf 1 * 2
#guard (Draw.masks 2).size == 540 * 2 ^ 2
#guard (Draw.masks 2).size > 539 * 2 ^ 2
#guard (Draw.masks 3).size == 3888
#guard (List.range 512).all (fun n => decide ((Draw.masks n).size ≤ 540 * n ^ 2))
#guard (Draw.voters 1 1 0 4).size == 150
#guard (Draw.voters 1 1 0 4).size != fuel 1 0 4

end Tapes.Tests
end RangeLIS.Lower.Whole
