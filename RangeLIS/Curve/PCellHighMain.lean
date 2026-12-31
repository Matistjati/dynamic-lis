import RangeLIS.Curve.PCellPrice
import RangeLIS.Curve.QHLegs
import RangeLIS.Curve.KPickRest
import RangeLIS.Curve.KBirthMain
import RangeLIS.Curve.KAdoptOk

/-!
# **D4, the high step**: `HighOk B highTool`

**Paper:** `lem:high-step`.

| statement | proof |
|---|---|
| `PicksOk`, `DeepOk`, `GeoOk`, `SameOk` | `picksOk`, `deepOk`, `geoOk`, `sameOk` |
| `HitOk`, `RestOk` | `hitOk`, `restOk` |
| `EventOk` | `eventOk`, from `HitOk` and `AdoptOk` |
| `PriceOk`, `NearOk`, `LegsOk`, `StandOk` | `priceOk`, `near_ok`, `legs_ok`, `standOk'` |
| `CloseOk`, `StayOk`, `ShiftsOk` | `closeOk`, `stay_ok`, `shifts_ok` |
| `GrabOk` | `grabOk` |
| `AdoptOk`, `BillOk` | `adoptOk`, `billOk` |
| `BirthOk` | `birthOk` |

No statement is open.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Comp

/-- (31) and P6 for both legs. -/
theorem legsOk (B : ℕ) : LegsOk B := legs_ok (near_ok (priceOk B))

/-- **The high step.** -/
theorem highOk (B : ℕ) : HighOk B highTool :=
  have picks := picksOk B
  high_of picks (birthOk B) (eventOk B (hitOk B) (adoptOk picks)) (restOk B) (closeOk picks) (deepOk B) (standOk' B (legsOk B)) (stay_ok (deepOk B)) (grabOk picks) (shifts_ok picks) (geoOk B) (sameOk B) (billOk picks)

end RangeLIS.Curve.Ind.Tall
