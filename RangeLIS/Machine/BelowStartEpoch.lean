import RangeLIS.Machine.BelowStartTerm
import RangeLIS.Machine.BelowEvent

/-!
# The n^(4/9) structure: a new term of the partition fits into words, at any moment

`term_build`: `tBuild` for any term that lies in the grid and has at most `n` points (`Seated`; every entry of a partition is one, `seated_of` in `BelowHalf/SizeEpoch.lean`). The first epoch of `startG` and every new epoch of an assignment build their terms so.

It is `term_build_of` (`BelowStartTerm.lean`) with what the small pieces of the program do with tickets and waves (`kit_ready` in `BelowEvent.lean`). The only hypothesis on the machine is `BelowSafe.Place`.
The whole epoch is `epoch_safe` (`BelowSafeRenewEpoch.lean`), from this theorem and `part_safe` (`BelowStartPart.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame

variable {σ : Setting} {env : Env}

/-- **A new term** of the partition of a grid. -/
theorem term_build (H : BelowSafe.Place σ env) {l : Entry} (hs : Seated env l) : C.RangeLIS.BelowHalf.Frame.Layers.tBuild.Safe σ env l (Below.dom σ) (Below.dom σ) :=
  term_build_of H H.span (by unfold Below.Ask.many; omega) (BelowSafe.kit_ready H).kit hs

end RangeLIS.Machine.BelowStart
