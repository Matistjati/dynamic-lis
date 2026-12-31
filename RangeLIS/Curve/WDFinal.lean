import RangeLIS.Curve.WDPart
import RangeLIS.Curve.GDeskGood

/-!
 # `DeskPart` for every step that uses the desk of `GDesk.lean`

**Paper:** `lem:group-points`, `lem:frozen`, `lem:group-line`.  `desk_part` belongs to `tab:desk`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

/-- **`DeskPart`.** -/
theorem desk_part (B : ℕ) (Φ : Step) (Ψ : Sense Φ) (hd : Desks B Φ) : DeskPart B Φ Ψ := desk_part_of (One.deskGood B) Φ Ψ hd

end RangeLIS.Curve.Ind
