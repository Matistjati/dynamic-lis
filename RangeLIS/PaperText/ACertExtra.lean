import RangeLIS.PaperText.ACertificateMain

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# An addition to `thm:certificate`(b) that is not in the text

The two further corners are needed only if the corridors change sides: if the same corridor is the lower one at the first and at the last cut
where they are apart, then `Δ(x₀,z₀) = Δ(x₁,z₁) = c` is enough. (`pairs_needed` in `ACertNeededPairs.lean`: otherwise each of the two corners
is needed.)
-/

namespace RangeLIS.PaperText

variable {W W₀ : ℕ → List ℕ} {k x₀ x₁ z₀ z₁ : ℕ} {p p' q q' : ℕ → ℕ} {c c₀ : ℕ → ℤ}

theorem certificate_same_side (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q') (hc : Certified W W₀ k p p' q q' c c₀) (C : ℤ)
    (h₀ : Δ W W₀ k x₀ z₀ = C) (h₁ : Δ W W₀ k x₁ z₁ = C) (η η' : ℕ) (hη : η ≤ k) (hη' : η' ≤ k)
    (hfirst : ∀ t < η, Meet p p' q q' t) (hlast : ∀ t ≤ k, η' < t → Meet p p' q q' t)
    (hside : (p' η < q η ∧ p' η' < q η') ∨ (q' η < p η ∧ q' η' < p η')) :
    ∀ x z, x₀ ≤ x → x ≤ x₁ → z₀ ≤ z → z ≤ z₁ → Δ W W₀ k x z = C := by
  intro x z h1 h2 h3 h4
  have f := lem_exchange_pairs hk hW hW₀ H hc η hη hfirst ((apart_iff (H.hpp' _ hη) (H.hqq' _ hη)).2 (hside.imp And.left And.left)) z h3 h4
  have g₀ := exchange_pairs_backward hk H hc hη' hlast (x := x₀) le_rfl H.hX
  have g₁ := exchange_pairs_backward hk H hc hη' hlast (x := x₁) H.hX le_rfl
  rcases hside with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · have := f.1 s1 x₀ x le_rfl h1 h2
    have := f.1 s1 x x₁ h1 h2 le_rfl
    have := g₀.1 s2 z₀ z le_rfl h3 h4
    have := g₁.1 s2 z z₁ h3 h4 le_rfl
    omega
  · have := f.2 s1 x₀ x le_rfl h1 h2
    have := f.2 s1 x x₁ h1 h2 le_rfl
    have := g₀.2 s2 z₀ z le_rfl h3 h4
    have := g₁.2 s2 z z₁ h3 h4 le_rfl
    omega

end RangeLIS.PaperText
