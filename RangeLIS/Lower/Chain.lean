module

public import RangeLIS.Lower.ChainFast

/-!
# HKNS15 Theorem 2.7 (deterministic, threshold reading) as a theorem about `omvChain`

A part of a larger file of the development: only what the theorems and tests of this project use, `omvChain_correct`,
`omvChain_fast`, `hkns15_chain`.
-/

@[expose] public section

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- **Correctness of the chain.** -/
theorem omvChain_correct (kb : ℕ) {γ κ θ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hθκ : (1 + γ) * θ * κ ≤ 1) (A : OuMvAlg) (hA : OuMvCorrect A γ κ) :
    OMvCorrect (omvChain kb γ θ A) :=
  omvChain_correct_aux kb hγ hκ hθ hθκ A hA

/-- **Time of the chain** (without correctness of `A`). -/
theorem omvChain_fast (kb : ℕ) {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (A : OuMvAlg)
    (hA : OuMvFast A γ κ) :
    ∃ θ : ℝ, 0 < θ ∧ (1 + γ) * θ * κ ≤ 1 ∧
      ∃ ε' : ℝ, 0 < ε' ∧ OMvFast ε' (omvChain kb γ θ A) :=
  omvChain_fast_aux kb hγ hκ A hA

/-- **HKNS15 Theorem 2.7, deterministic, threshold reading, as a construction**: a correct and
fast γ-OuMv algorithm above `n3 ≥ (n1n2)^κ` gives the correct OMv algorithm `omvChain kb γ θ A`
with total time `O(n^{3−ε'})`. -/
theorem hkns15_chain (kb : ℕ) {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (A : OuMvAlg)
    (hc : OuMvCorrect A γ κ) (hf : OuMvFast A γ κ) :
    ∃ θ : ℝ, 0 < θ ∧ OMvCorrect (omvChain kb γ θ A) ∧
      ∃ ε' : ℝ, 0 < ε' ∧ OMvFast ε' (omvChain kb γ θ A) := by
  obtain ⟨θ, hθ, hθκ, ε', hε', hF⟩ := omvChain_fast kb hγ hκ A hf
  exact ⟨θ, hθ, omvChain_correct kb hγ hκ hθ hθκ A hc, ε', hε', hF⟩

end RangeLIS.Lower.Infer
