import RangeLIS.Machine.BlocksSafeK9event
import RangeLIS.Machine.BlocksSafeK9short

/-!
# The numbers of an operation fit: the statements for the `Legs*.lean` and `Face*.lean` (all proved)

Import this file to use the indices of a strip in a program. It has no text of its own; the theorems are in namespace `RangeLIS.Machine.BlocksSafe`.

* The leg index: `leg_build` (`BlocksSafeK9leg.lean`), `leg_front`, `leg_back`, `leg_near`, `leg_event`, `leg_event_length`, `leg_event_near` (`BlocksSafeK9event.lean`).
* The short index: `short_build`, `short_read`, `short_near`, `short_event`, `short_event_near` (`BlocksSafeK9short.lean`).
* `legs_build` (`BlocksSafeLegsBuild.lean`), `legs_read`, `legs_read_near` (`BlocksSafePass.lean`), `legs_toggle`, `legs_spans` (`BlocksSafeEvent.lean`).

`P` bounds the coordinates at the build, `n + 1` and the width of the strip, and there are at most `m` points and `m` marks. The numbers in an index are at most `K9.cap P m`, the sums after `k` events at most `K9.grown P m k`
(`SizeFace.lean`: `leg_new`, `leg_change`, `short_new`, `short_change` give the invariants `K9.Leg P m k`, `K9.Short P m k`). The only hypothesis on the machine is `Room σ (K9.cap P m) (K9.grown P m k)`.
Each read is safe and its value is bounded; each event is safe and the numbers that it returns are bounded.

What they do not say: that a program has `K9.Leg` or `K9.Short` at the moment of each call; that belongs to the program.
-/
