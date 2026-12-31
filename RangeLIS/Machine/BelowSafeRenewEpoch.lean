import RangeLIS.Machine.BelowSafeEpoch
import RangeLIS.Machine.BelowStartEpoch

/-!
# The conditions of an assignment, n^(4/9) structure: a new epoch, put together

`epoch_safe` and `renew_safe`, for any points on the grid and for any proper slots. Both rest on `term_build` (`BelowStartEpoch.lean`).
`renew_safe` is what `below_lis` needs under the name `epoch_renew` (`BelowJoinParts.lean`). The first epoch of `startG` and every new epoch of an assignment are of this form.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame WaveLIS
open RangeLIS.BelowHalf.Scale (side)

variable {σ : Setting}

/-- **A new epoch** from any points on the grid. -/
theorem epoch_safe {env : Env} (H : Place σ env) {Z : List Point} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n) :
    C.RangeLIS.BelowHalf.Frame.Layers.eOpn.Safe σ env Z (Below.dom σ) (Below.dom σ) :=
  epoch_of H.start hs hZ hn fun _ _ => BelowStart.term_build H

/-- **A new epoch from the mirror.** -/
theorem renew_safe {n Y : ℕ} {ws : List ℕ} (H : Place σ (Env.std n (side n) Y ws)) (hY : Y ≤ 24 * n) {M : Array (Option ℕ)} (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y) :
    C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe σ (Env.std n (side n) Y ws) M (Below.dom σ) (Below.dom σ) :=
  renew_term H H.start hY hM hl (BelowStart.term_build H)

end RangeLIS.Machine.BelowSafe
