import RangeLIS.Curve.RSwap

/-!
# The theorems `swapGood` and `swapReads`

**Paper:** `lem:renew`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Vec vecGood)
open RangeLIS.BelowHalf.Dual (liveGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- **R4**: "a live maximum on `M, b` can be replaced by one on `M', b'` for cost `≲ 1 + k`. This gives all runs of `G' - G`. Persistent versions remain readable." -/
def swapGood : {P // SwapGood P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₂, h₂⟩ := liveGood
  obtain ⟨P₃, h₃⟩ := pointsGood
  obtain ⟨P₄, h₄⟩ := runsGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => rSwapF P₁ P₂ P₃ P₄ n κ := by unfold rSwapF swapK renewF; cheap
  refine ⟨P, fun n κ φ ρ k B M₀ b₀ G₀ g₀ u₀ hB n1 n2 R M M' b G m Q ws hR hm hPa hQ => ?_⟩
  obtain ⟨G', ⟨a1, a2, a3⟩, a4⟩ := swap_spec h₁ h₂ h₃ h₄ (ws := ws) hB n1 n2 hR hm hPa hQ
  exact ⟨G', a1, a2, a3, a4.trans (Nat.mul_le_mul_right _ (hP n κ))⟩

/-- **R4 with the reads of the new version.** -/
def swapReads : {P // SwapReads P} := by
  obtain ⟨P₁, h₁⟩ := swapGood
  obtain ⟨P₂, h₂⟩ := liveGood
  refine ⟨P₂, fun n κ φ ρ k B M₀ b₀ G₀ g₀ u₀ hB n1 n2 R M M' b G m m' Q ws hR hm hm' hPa hQ => ?_⟩
  obtain ⟨G', a1, -⟩ := h₁ n κ φ ρ k B M₀ b₀ G₀ g₀ u₀ hB n1 n2 R M M' b G m Q ws hR hm hPa hQ
  exact ⟨G', a1.top, fun j hj => ((h₂ n κ B _ M₀ b₀ G₀ g₀ u₀ hB n1 n2).2 _ M' _ G' m' a1 hm').1 j hj⟩

end RangeLIS.Curve
