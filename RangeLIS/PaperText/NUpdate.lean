import RangeLIS.PaperText.NPsi
import RangeLIS.PaperText.DUpdate

/-! # app-strip, "Update": the new sentences

The two halves of the keys (`k ≥ k₀` and `k ≤ k₀`), the leaf, and the new entry from the product (`new_entry`). The search for
one value `π(ξ)` is `update_first_rise` (`DNodeKey.lean`). -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Strip

open RangeLIS.PaperText Legs

variable {M Y : ℕ} {P A : Finset Pair} {Γ Γ' : Staircase M Y} {d : ℤ} {c : Pair}

/-- "As `u₂ ≤ k₀ < v₂`, the maximum in (node) is the larger one of the maxima over `k ≥ k₀` and over `k ≤ k₀`." -/
theorem halves (hP : PointSet M Y P) {s t k₀ : ℕ} (hsN : s ≤ M + Y) (htN : t ≤ M + Y) (h1 : (Γ s).1 ≤ d) (h2 : d ≤ (Γ' t).1) {x x' : ℤ}
    (hx : IsMax (Finset.Icc k₀ Y) (fun k => CC P Γ d s k + DD P Γ' d k t) x) (hx' : IsMax (Finset.Icc 0 k₀) (fun k => CC P Γ d s k + DD P Γ' d k t) x') :
    ch P (Γ s) (Γ' t) = max x x' := by
  have main := eq_node_c (M := M) (Y := Y) hP.injPos (Γ.vert hsN) (Γ'.vert htN) h1 h2
  change IsMax (Finset.range (Y + 1)) (fun k => CC P Γ d s k + DD P Γ' d k t) _ at main
  obtain ⟨a, k, hk1, e⟩ := main
  apply le_antisymm
  · rw [← e, Finset.mem_range] at *
    by_cases hc : k₀ ≤ k
    · exact (hx.1 k (Finset.mem_Icc.mpr ⟨hc, by omega⟩)).trans (le_max_left _ _)
    · exact (hx'.1 k (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)).trans (le_max_right _ _)
  · obtain ⟨k₁, b1, e1⟩ := hx.2
    obtain ⟨k₂, b2, e2⟩ := hx'.2
    rw [Finset.mem_Icc] at b1 b2
    rw [max_le_iff, ← e1, ← e2]
    exact ⟨a k₁ (Finset.mem_range.mpr (by omega)), a k₂ (Finset.mem_range.mpr (by omega))⟩

/-- "The second becomes the first if we turn everything by `180` degrees: then `k` becomes `Y-k`, and starts and ends change their roles. Below we use only `u₂ ≤ k₀ ≤ v₂`, and this
stays true." The sums are `update_turn`. -/
theorem halves_turn (u v : Pair) (k₀ : ℤ) : (∀ k : ℤ, k ≤ k₀ ↔ (Y : ℤ) - k₀ ≤ Y - k) ∧
    (u.2 ≤ k₀ ∧ k₀ ≤ v.2 → (turnV M Y v).2 ≤ Y - k₀ ∧ Y - k₀ ≤ (turnV M Y u).2) := by
  refine ⟨fun k => by omega, fun ⟨h1, h2⟩ => ?_⟩
  unfold turnV; constructor <;> dsimp only <;> omega

/-- "In the leaf, which has only the position `j*`, `K` is `1` there if `c` is present, and `0` if not." (`there`: where `u < c ≤ v`.) -/
theorem leaf_entry {u v : Pair} (h1 : u ≺ c) (h2 : c ≤ v) : ch {c} u v = 1 ∧ ch ∅ u v = 0 := by
  have huv : u ≤ v := ⟨h1.1.le.trans h2.1, h1.2.le.trans h2.2⟩
  refine ⟨?_, ch_empty_rect (fun c h => absurd h (Finset.notMem_empty c)) huv⟩
  unfold ch
  rw [ite_eq_left huv]
  have e : (({c} : Finset Pair).filter fun x => u ≺ x ∧ x ≤ v) = {c} := by
    ext x; rw [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ h1, h ▸ h2⟩⟩
  rw [e]
  have a : len ({c} : Finset Pair) ≤ 1 := by rw [len_le_iff]; intro C hC _; simpa using Finset.card_le_card hC
  have b : 1 ≤ len ({c} : Finset Pair) := by
    have := card_le_len (A := {c}) (C := {c}) (Finset.Subset.refl _) fun x hx y hy h => absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) h
    simpa using this
  exact_mod_cast le_antisymm a b

/-- **The maximum over `k ≥ k₀` from the product**: with the lists `λ_j`, `δ_j` of `update_upper` and the product `π` of the two orders,
`max_{k₀≤k≤Y} (C(s,k)+D(k,t)) = C(s,k₀) + D(k₀,t) + t' - #{ξ > s' : π(ξ) ≤ t'}`. -/
theorem new_entry (hP : PointSet M Y P) {Λ : ℕ} (hΛ : len P ≤ Λ) {s₀ sh k₀ t₀ t₁ : ℕ} (hs : s₀ ≤ sh) (hsN : sh ≤ M + Y) (hk : k₀ ≤ Y)
    (hkey : (Γ sh).2 ≤ k₀) (htt : t₀ ≤ t₁) (htN : t₁ ≤ M + Y) : ∃ (q : ℕ) (kk lam δ : ℕ → ℕ), q ≤ Λ ∧ Growth (CC P Γ d) s₀ sh k₀ Y q kk lam ∧
      (∀ j, 1 ≤ j → j ≤ q → t₀ ≤ δ j ∧ δ j ≤ t₁ + 1) ∧ ∀ π' π'' π, Lists q lam π' → Places q δ π'' → IsProduct q π' π'' π →
        ∀ s t, s₀ ≤ s → s ≤ sh → t₀ ≤ t → t ≤ t₁ → IsMax (Finset.Icc k₀ Y) (fun k => CC P Γ d s k + DD P Γ' d k t)
          (CC P Γ d s k₀ + DD P Γ' d k₀ t + ((below δ q t : ℤ) - Sig q π (below lam q s) (below δ q t))) := by
  obtain ⟨q, kk, lam, δ, h1, h2, h3, h4⟩ := update_upper (Γ := Γ) (Γ' := Γ') (d := d) hP hΛ hs hsN hk hkey htt htN
  exact ⟨q, kk, lam, δ, h1, h2, h3, fun π' π'' π a b e s t x1 x2 x3 x4 => h4 s t x1 x2 x3 x4 _ (Psi_product a b e s t)⟩

end RangeLIS.PaperText.Cube.Strip
