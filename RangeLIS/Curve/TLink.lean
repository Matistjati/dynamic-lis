import RangeLIS.Curve.TCell
import RangeLIS.Curve.TServices

/-!
# T3 and T5: the raw screen of a high cell is a service of the comparison of two dates

**Paper:** `lem:endpoints`, `lem:dates`.

`Services.back` and `Services.fwd` of T5 are, for a high term, the program `cellT` with the solver of the retirement and of the birth.  The endpoint is `T false` in both cases; so one theorem serves both.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat)
open DynLIS.CubeOuter (lg)

variable {E : List Leg} {x₀ x₁ z₀ z₁ : ℤ} {T : Bool → Mat} {g κ n : ℕ}

/-- **T3 gives the screens that T5 uses**: `k` events on the span, the allowance `p` of the term (`P_C` in the text), flags `φ' k`. -/
theorem cell_tests (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) {φ' p k : ℕ} (hf : 4 * redsOf E + g ≤ φ' * k) (hp : loads E ≤ p + k) :
    Tests n (cellT (E.map Prod.fst)) ⟨x₀, x₁, z₀, z₁⟩ (fun x j => T true x j - T false x j) (2800 * ((κ + 1) * lg n * lg n) * (E.length + 1)) φ' p k := by
  intro L hn ho hL
  have hb : ∀ b ∈ L, b.In (full x₀ x₁ z₀ z₁) := fun b hb => by
    obtain ⟨h1, h2⟩ := hL b hb
    unfold Box.Proper at h1; unfold Box.Within at h2; dsimp only at h2
    refine ⟨by omega, fun x j hx => ?_⟩
    unfold Box.Has at hx
    unfold full RangeLIS.BelowHalf.Meet.Shape.Feas RangeLIS.BelowHalf.Meet.Shape.Row; dsimp only; omega
  obtain ⟨h1, h2, h3⟩ := cell_good h hb ho hn
  refine ⟨h1.imp fun b o h c hc x j hx _ => h c hc x j hx, h2.trans hf, h3.trans ?_⟩
  set V := (κ + 1) * lg n * lg n
  have e1 : 2800 * V * (E.length + 1) * (L.length + 1 + p + k) = 2800 * (V * ((L.length + 1) * (E.length + 1) + (p + k) * (E.length + 1))) := by ring
  rw [e1]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hp.trans ?_) _))
  exact Nat.le_mul_of_pos_right _ (by omega)

end RangeLIS.Curve
