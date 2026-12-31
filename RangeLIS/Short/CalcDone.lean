import RangeLIS.Short.CalcMain
import RangeLIS.Short.GroupIntClaim

/-!
# Short proof, thm:calc, with the programs of the three group lemmas
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

/-- **The program of thm:calc.** -/
def calcFull {τ : Type} (n : ℕ) (C : CalcData) (d e : ℤ) (K : Desk τ) (X : Parts) (k : ℕ) : Curve.Screen := calcWith ⟨Grp.pointsG, Grp.groupB, Grp.intsG⟩ n C d e K X k

/-- **thm:calc (Calculation).** -/
theorem calc_done : CalcClaim calcFull := thm_calc_of Grp.points_claim Grp.boxes_claim Grp.intervals_claim

end RangeLIS.Short.Calcul
