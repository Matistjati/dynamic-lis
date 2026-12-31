import RangeLIS.Machine.HandPass

/-!
# Hand-counted functions, 4: binary search and merge sort

The programs are in `Pairs.lean`. Here is the rule for `bsearch` with conditions on its arguments only. The rule for `msort` (`msortRule`) has no
condition on sizes: they follow from the count.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.dupNamespace false

namespace RangeLIS.Machine

open Steps Hand C.RangeLIS.Machine.P.RangeLIS

variable {σ : Setting}

/-- The test is only made between the bounds, and `lo + hi` fits. -/
theorem bsearch_ok {p : ℕ → Bool} {D : ℕ → Prop} {lo hi : ℕ} (h : Small σ (2 * hi)) (hD : ∀ i ∈ Finset.Ico lo hi, D i) : bsearch.Safe σ p lo hi D := by
  refine ⟨fun lo hi => Small σ (2 * hi) ∧ ∀ i ∈ Finset.Ico lo hi, D i, ⟨h, hD⟩, ?_⟩
  rintro lo hi ⟨h, hD⟩
  simp only [Finset.mem_Ico] at hD ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
  · exact h.fits' (by omega)
  · exact hD _ (by omega)
  all_goals first
    | exact h.fits' (by omega)
    | exact ⟨h.mono (by omega), fun i hi => hD i (by omega)⟩

variable {n K : ℕ} {ρ c₁ c₂ c₃ : V} {κ₁ κ₂ κ₃ : ℕ}

/-- **`bsearch`**: `2 hi` must fit, and the test may be made for `lo ≤ i < hi`. -/
@[cert] theorem bsearchRule {p : ℕ → Bool} {lo hi k₁ K₁ : ℕ} {D : ℕ → Prop} (h₁ : Cert σ n K ρ p c₁ (Ty.fn σ k₁ K₁ (Ty.nat σ) D fun _ => Ty.bool) κ₁)
    (h₂ : Cert σ n K ρ lo c₂ (Ty.nat σ) κ₂) (h₃ : Cert σ n K ρ hi c₃ (Ty.nat σ) κ₃) (hK : bsearch.req (p_fk := k₁) (p_fK := K₁) ≤ K)
    (small : Small σ (2 * hi)) (hD : ∀ i ∈ Finset.Ico lo hi, D i) :
    Cert σ n K ρ (P.RangeLIS.bsearch p lo hi) (seq (both c₁ (both c₂ c₃)) bsearch.code) (Ty.steps (Ty.nat σ))
      (κ₁ + (κ₂ + κ₃ + 3) + 3 + bsearch.k (p_fk := k₁) + 2) := bsearch.cert p lo hi h₁ h₂ h₃ hK (bsearch_ok small hD)

end RangeLIS.Machine
