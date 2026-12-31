import RangeLIS.PaperText.DNodeBuild

/-!
# Appendix "The matrix of a strip under one change", *Build*, continued, and the first lines of *Update*
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {P A : Finset Pair} {Γ Γ' : Staircase M Y} {d : ℤ}

/-- *Build*: "if we delete … a key without a point, then the pair `(ξ,π(ξ))` of the two steps through it disappears, and
the other pairs stay." -/
theorem delete_key {Γ Γ' : Staircase M (Y + 1)} {G G' : Staircase M Y} {k : ℤ} (hk : ∀ a ∈ A, a.2 ≠ k) {ξ₀ η₀ : ℕ}
    (hξ : NorthAt Γ ξ₀ k) (hη : NorthAt Γ' η₀ k) (hG : ∀ s ≤ M + Y, G s = delKey k (Γ (up ξ₀ s)))
    (hG' : ∀ t ≤ M + Y, G' t = delKey k (Γ' (up η₀ t))) {π π₁ : ℕ → ℕ} (h : IsKernel A Γ Γ' π)
    (h₁ : IsKernel (A.image (delKey k)) G G' π₁) :
    π ξ₀ = η₀ ∧ ∀ ξ, 1 ≤ ξ → ξ ≤ M + Y → π (up ξ₀ ξ) = up η₀ (π₁ ξ) := by
  have e0 := (kernel_north h hξ hk).unique hη
  refine ⟨e0, fun ξ h1 h2 => kernel_collapse (by omega) h h₁ ⟨hξ.1, hξ.2.1⟩ e0 h1 h2 fun t ht => ?_⟩
  obtain ⟨x1, x2, x3, x4⟩ := hξ
  have hk0 : (Γ ξ₀).1 = (Γ (ξ₀ - 1)).1 := by
    have := Γ.diag x2; have := Γ.diag (show ξ₀ - 1 ≤ M + (Y + 1) by omega); omega
  have hp : G (ξ - 1) = delKey k (Γ (up ξ₀ ξ - 1)) := by
    rw [hG _ (by omega)]
    rcases lt_trichotomy ξ ξ₀ with hl | hl | hl
    · rw [show up ξ₀ (ξ - 1) = ξ - 1 from ite_eq_left (by omega), show up ξ₀ ξ = ξ from ite_eq_left hl]
    · subst hl
      rw [show up ξ (ξ - 1) = ξ - 1 from ite_eq_left (by omega), show up ξ ξ = ξ + 1 from ite_eq_right (by omega),
        Nat.add_sub_cancel]
      unfold delKey
      rw [x3, x4, ite_eq_left le_rfl, ite_eq_right (by omega), hk0]
    · rw [show up ξ₀ (ξ - 1) = ξ - 1 + 1 from ite_eq_right (by omega),
        show up ξ₀ ξ = ξ + 1 from ite_eq_right (by omega), Nat.add_sub_cancel, Nat.sub_add_cancel h1]
  have hside : k ≤ (Γ (up ξ₀ ξ)).2 ↔ k ≤ (Γ (up ξ₀ ξ - 1)).2 := by
    unfold up
    split_ifs with hl
    · have := (Γ.nw (show ξ ≤ ξ₀ - 1 by omega) (by omega)).2
      have := (Γ.nw (show ξ - 1 ≤ ξ₀ - 1 by omega) (by omega)).2
      omega
    · rw [Nat.add_sub_cancel]
      have := (Γ.nw (show ξ₀ ≤ ξ by omega) (by omega)).2
      have := (Γ.nw (show ξ₀ ≤ ξ + 1 by omega) (by omega)).2
      omega
  unfold KM
  rw [hG ξ h2, hp, hG' t ht, ch_delKey hk, ch_delKey hk]
  simp only [hside]
  unfold delKey
  simp only [hside]
  split_ifs <;> ring

/-- *Build*, the inner node, values from the second case: a step `ξ` that does not come after the last start with
`u₁ ≥ d` (number `s_d`) has the value of the second child. -/
theorem build_known_b {π π' : ℕ → ℕ} (h : IsKernel P Γ Γ' π) (h' : IsKernel (right P d) Γ Γ' π') {ξ sd : ℕ}
    (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (hs : ∀ s ≤ M + Y, d ≤ (Γ s).1 ↔ s ≤ sd) (hξ : ξ ≤ sd) : π ξ = π' ξ := by
  refine (kernel_read (t₀ := 0) h h' h1 h2 fun t _ _ => ?_).2 (h'.range h1 h2).1
  unfold KM
  rw [eq_node_b ((hs ξ h2).mpr hξ), eq_node_b ((hs (ξ - 1) (by omega)).mpr (by omega))]

/-- *Build*, the inner node, values from the first case: `π(ξ)` is after the last end with `v₁ ≥ d` (number `t_d`) if and
only if the value of the first child is, and then they are equal.  (All other `ξ` come after `s_d` and have
`π(ξ) ≤ t_d`; there the rows `≥ s_d` and the columns `≤ t_d` have `u₁ ≤ d ≤ v₁`, so they are given by the product.) -/
theorem build_known_a {π π' : ℕ → ℕ} (h : IsKernel P Γ Γ' π) (h' : IsKernel (left P d) Γ Γ' π') {ξ td : ℕ}
    (hd : 0 ≤ d) (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (ht : ∀ t ≤ M + Y, d ≤ (Γ' t).1 ↔ t ≤ td) :
    (td < π ξ ↔ td < π' ξ) ∧ (td < π' ξ → π ξ = π' ξ) := by
  refine kernel_read h h' h1 h2 fun t h3 h4 => ?_
  have hv : (Γ' t).1 ≤ d := by
    by_contra hc
    by_cases h5 : t < M + Y
    · have h6 := (ht (t + 1) h5).mp (by rcases Γ'.step t h5 with e | e <;> rw [e] <;> simp only <;> omega)
      omega
    · obtain rfl : t = M + Y := by omega
      rw [Γ'.stop] at hc; simp only at hc; omega
  unfold KM
  rw [eq_node_a (P := P) (u := Γ ξ) hv, eq_node_a (P := P) (u := Γ (ξ - 1)) hv]

/-- The rows and columns of the product: "step `ξ` comes after the last start with `u₁ ≥ d` and `π(ξ)` is not after the
last end with `v₁ ≥ d`". -/
theorem build_product {ξ sd t td : ℕ} (hd : d ≤ M) (h2 : ξ ≤ M + Y) (hs : ∀ s ≤ M + Y, d ≤ (Γ s).1 ↔ s ≤ sd)
    (ht : ∀ t ≤ M + Y, d ≤ (Γ' t).1 ↔ t ≤ td) (hξ : sd < ξ) (h3 : t ≤ td) (h4 : t ≤ M + Y) :
    ((Γ ξ).1 ≤ d ∧ (Γ (ξ - 1)).1 ≤ d) ∧ d ≤ (Γ' t).1 := by
  have a : ¬ d ≤ (Γ ξ).1 := fun h => by have := (hs ξ h2).mp h; omega
  refine ⟨⟨by omega, ?_⟩, (ht t h4).mpr h3⟩
  have h5 := Γ.step (ξ - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h5
  rcases h5 with e | e
  · have := congrArg Prod.fst e; simp only at this; omega
  · have := congrArg Prod.fst e; simp only at this; omega

/-- *Update*: "the new `π(ξ)` is the first `t ∈ [t₀,t₁+1]` at which `K(ξ,t)-K(ξ-1,t)` has risen, and is found by binary
search": from `t₀` on, "has risen" (compared with `t₀-1`) is no before `π(ξ)` and yes from `π(ξ)` on. -/
theorem update_first_rise {π : ℕ → ℕ} (h : IsKernel P Γ Γ' π) {ξ t₀ : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (h0 : 1 ≤ t₀)
    (hπ : t₀ ≤ π ξ) : ∀ t, t₀ ≤ t → t ≤ M + Y →
      (KM P Γ Γ' ξ (t₀ - 1) - KM P Γ Γ' (ξ - 1) (t₀ - 1) < KM P Γ Γ' ξ t - KM P Γ Γ' (ξ - 1) t ↔ π ξ ≤ t) := by
  intro t h3 h4
  have e := h.step h1 h2 h4
  have e' := h.step h1 h2 (show t₀ - 1 ≤ M + Y by omega)
  rw [ite_eq_right (by omega)] at e'
  split_ifs at e <;> omega

end RangeLIS.PaperText
