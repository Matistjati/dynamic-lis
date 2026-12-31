import RangeLIS.PaperText.DNode

/-!
# Appendix "The matrix of a strip under one change", *Build*

* `delete_position`, `delete_key`: "if we delete a position or a key without a point, then the pair `(ξ, π(ξ))` of the
  two steps through it disappears, and the other pairs stay";
* `build_known_b`, `build_known_a`: the values `π(ξ)` that are "known from one of the first two cases".
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {P A : Finset Pair} {Γ Γ' : Staircase M Y} {d : ℤ}

namespace Legs

/-- Two kernels whose rows `ξ-1` and `ξ` have the same difference at all columns `≥ t₀` agree there. -/
theorem kernel_read {A' : Finset Pair} {π π' : ℕ → ℕ} (h : IsKernel A Γ Γ' π) (h' : IsKernel A' Γ Γ' π') {ξ t₀ : ℕ}
    (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (ht : ∀ t, t₀ ≤ t → t ≤ M + Y →
      KM A Γ Γ' ξ t - KM A Γ Γ' (ξ - 1) t = KM A' Γ Γ' ξ t - KM A' Γ Γ' (ξ - 1) t) :
    (t₀ < π ξ ↔ t₀ < π' ξ) ∧ (t₀ < π' ξ → π ξ = π' ξ) := by
  have r := h.range h1 h2; have r' := h'.range h1 h2
  have key : ∀ t, t₀ ≤ t → t ≤ M + Y → (π ξ ≤ t ↔ π' ξ ≤ t) := by
    intro t h3 h4
    have e := h.step h1 h2 h4; have e' := h'.step h1 h2 h4
    rw [ht t h3 h4, ← e'] at e
    split_ifs at e <;> omega
  have first : t₀ < π ξ ↔ t₀ < π' ξ := by
    by_cases h0 : t₀ ≤ M + Y
    · have := key t₀ le_rfl h0; omega
    · omega
  refine ⟨first, fun h3 => ?_⟩
  have a := key (π' ξ) h3.le r'.2
  have b := key (π ξ) (first.mpr h3).le r.2
  omega

/-- The number that `x` has if a number `a` is put in: `x` for `x < a`, and `x+1` from `a` on. -/
def up (a x : ℕ) : ℕ := if x < a then x else x + 1

/-- The common part of the two deletions. -/
theorem kernel_collapse {M₁ Y₁ : ℕ} {A₁ : Finset Pair} {G G' : Staircase M₁ Y₁} (hN : M₁ + Y₁ + 1 = M + Y)
    {π π₁ : ℕ → ℕ} (h : IsKernel A Γ Γ' π) (h₁ : IsKernel A₁ G G' π₁) {ξ₀ η₀ : ℕ} (hξ : 1 ≤ ξ₀ ∧ ξ₀ ≤ M + Y)
    (hπ : π ξ₀ = η₀) {ξ : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M₁ + Y₁)
    (hK : ∀ t ≤ M₁ + Y₁, KM A₁ G G' ξ t - KM A₁ G G' (ξ - 1) t + ((G ξ).2 - (G (ξ - 1)).2) =
      KM A Γ Γ' (up ξ₀ ξ) (up η₀ t) - KM A Γ Γ' (up ξ₀ ξ - 1) (up η₀ t) +
        ((Γ (up ξ₀ ξ)).2 - (Γ (up ξ₀ ξ - 1)).2)) : π (up ξ₀ ξ) = up η₀ (π₁ ξ) := by
  have hη := h.range hξ.1 hξ.2
  rw [hπ] at hη
  have u1 : 1 ≤ up ξ₀ ξ ∧ up ξ₀ ξ ≤ M + Y ∧ up ξ₀ ξ ≠ ξ₀ := by unfold up; split_ifs <;> omega
  have r := h.range u1.1 u1.2.1; have r₁ := h₁.range h1 h2
  have hne : π (up ξ₀ ξ) ≠ η₀ := fun e =>
    u1.2.2 (h.bij.injOn ⟨u1.1, u1.2.1⟩ ⟨hξ.1, hξ.2⟩ (e.trans hπ.symm))
  have key : ∀ t ≤ M₁ + Y₁, (π₁ ξ ≤ t ↔ π (up ξ₀ ξ) ≤ up η₀ t) := by
    intro t ht
    have ut : up η₀ t ≤ M + Y := by unfold up; split_ifs <;> omega
    have e := h.step u1.1 u1.2.1 ut; have e₁ := h₁.step h1 h2 ht
    rw [hK t ht, ← e] at e₁
    split_ifs at e₁ <;> omega
  have a := key (π₁ ξ) r₁.2
  have b := key (π₁ ξ - 1) (by omega)
  generalize π (up ξ₀ ξ) = x at *
  unfold up at a b ⊢
  split_ifs at a b ⊢ <;> omega

/-- Delete the position `j`: the positions after it move by one. -/
def delPos (j : ℤ) (u : Pair) : Pair := (if j ≤ u.1 then u.1 - 1 else u.1, u.2)
/-- Delete the key `k`: the keys above it move by one. -/
def delKey (k : ℤ) (u : Pair) : Pair := (u.1, if k ≤ u.2 then u.2 - 1 else u.2)

theorem ch_delPos {j : ℤ} (hj : ∀ a ∈ A, a.1 ≠ j) (u v : Pair) :
    ch (A.image (delPos j)) (delPos j u) (delPos j v) = ch A u v + if j ≤ u.1 ∧ v.1 < j then 1 else 0 := by
  by_cases h : u ≤ v
  · have h1 := h.1; have h2 := h.2
    rw [ite_eq_right (by omega), add_zero]
    have h' : delPos j u ≤ delPos j v := ⟨by unfold delPos; simp only; split_ifs <;> omega, h2⟩
    unfold ch
    rw [ite_eq_left h, ite_eq_left h', Finset.filter_image]
    have e : (A.filter fun c => delPos j u ≺ delPos j c ∧ delPos j c ≤ delPos j v) = A.filter fun c => u ≺ c ∧ c ≤ v := by
      apply Finset.filter_congr
      intro c hc
      have := hj c hc
      unfold delPos
      constructor
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩
        simp only at a1 a2 a3 a4
        exact ⟨⟨by split_ifs at a1 <;> omega, a2⟩, by split_ifs at a3 <;> omega, a4⟩
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩
        exact ⟨⟨by simp only; split_ifs <;> omega, a2⟩, by simp only; split_ifs <;> omega, a4⟩
    rw [e]
    congr 1
    have mono : ∀ x ∈ A, ∀ y ∈ A, (delPos j x ≺ delPos j y ↔ x ≺ y) := by
      intro x hx y hy
      have a := hj x hx; have b := hj y hy
      unfold delPos
      constructor
      · rintro ⟨a1, a2⟩; simp only at a1 a2; exact ⟨by split_ifs at a1 <;> omega, a2⟩
      · rintro ⟨a1, a2⟩; exact ⟨by simp only; split_ifs <;> omega, a2⟩
    have inj : ∀ x ∈ A, ∀ y ∈ A, delPos j x = delPos j y → x = y := by
      intro x hx y hy e
      have a := hj x hx; have b := hj y hy
      unfold delPos at e
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      simp only at e1 e2
      exact Prod.ext (by split_ifs at e1 <;> omega) e2
    exact len_image_on (Finset.filter_subset _ _) inj mono
  · rw [ch_of_not_le h]
    by_cases h' : delPos j u ≤ delPos j v
    · obtain ⟨h1, h2⟩ := id h'
      have h3 : ¬ u.1 ≤ v.1 := fun h3 => h ⟨h3, h2⟩
      simp only [delPos] at h1 h2
      have h4 : j = u.1 ∧ v.1 = j - 1 := by split_ifs at h1 <;> omega
      rw [ch_empty_rect (u := delPos j u) (v := delPos j v) _ h', ite_eq_left (by omega)]
      · omega
      · rintro c _ ⟨a, b⟩
        have a1 := a.1; have b1 := b.1
        simp only [delPos] at a1 b1
        split_ifs at a1 b1 <;> omega
    · rw [ch_of_not_le h']
      unfold delPos
      simp only
      split_ifs <;> omega

theorem ch_delKey {k : ℤ} (hk : ∀ a ∈ A, a.2 ≠ k) (u v : Pair) :
    ch (A.image (delKey k)) (delKey k u) (delKey k v) = ch A u v + if k ≤ u.2 ∧ v.2 < k then 1 else 0 := by
  by_cases h : u ≤ v
  · have h1 := h.1; have h2 := h.2
    rw [ite_eq_right (by omega), add_zero]
    have h' : delKey k u ≤ delKey k v := ⟨h1, by unfold delKey; simp only; split_ifs <;> omega⟩
    unfold ch
    rw [ite_eq_left h, ite_eq_left h', Finset.filter_image]
    have e : (A.filter fun c => delKey k u ≺ delKey k c ∧ delKey k c ≤ delKey k v) = A.filter fun c => u ≺ c ∧ c ≤ v := by
      apply Finset.filter_congr
      intro c hc
      have := hk c hc
      unfold delKey
      constructor
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩
        simp only at a1 a2 a3 a4
        exact ⟨⟨a1, by split_ifs at a2 <;> omega⟩, a3, by split_ifs at a4 <;> omega⟩
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩
        exact ⟨⟨a1, by simp only; split_ifs <;> omega⟩, a3, by simp only; split_ifs <;> omega⟩
    rw [e]
    congr 1
    have mono : ∀ x ∈ A, ∀ y ∈ A, (delKey k x ≺ delKey k y ↔ x ≺ y) := by
      intro x hx y hy
      have a := hk x hx; have b := hk y hy
      unfold delKey
      constructor
      · rintro ⟨a1, a2⟩; simp only at a1 a2; exact ⟨a1, by split_ifs at a2 <;> omega⟩
      · rintro ⟨a1, a2⟩; exact ⟨a1, by simp only; split_ifs <;> omega⟩
    have inj : ∀ x ∈ A, ∀ y ∈ A, delKey k x = delKey k y → x = y := by
      intro x hx y hy e
      have a := hk x hx; have b := hk y hy
      unfold delKey at e
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      simp only at e1 e2
      exact Prod.ext e1 (by split_ifs at e2 <;> omega)
    exact len_image_on (Finset.filter_subset _ _) inj mono
  · rw [ch_of_not_le h]
    by_cases h' : delKey k u ≤ delKey k v
    · obtain ⟨h1, h2⟩ := id h'
      have h3 : ¬ u.2 ≤ v.2 := fun h3 => h ⟨h1, h3⟩
      simp only [delKey] at h1 h2
      have h4 : k = u.2 ∧ v.2 = k - 1 := by split_ifs at h2 <;> omega
      rw [ch_empty_rect (u := delKey k u) (v := delKey k v) _ h', ite_eq_left (by omega)]
      · omega
      · rintro c _ ⟨a, b⟩
        have a1 := a.2; have b1 := b.2
        simp only [delKey] at a1 b1
        split_ifs at a1 b1 <;> omega
    · rw [ch_of_not_le h']
      unfold delKey
      simp only
      split_ifs <;> omega

end Legs

/-- *Build*: "if we delete a position … without a point, then the pair `(ξ,π(ξ))` of the two steps through it disappears,
and the other pairs stay."  `G`, `G'` are the staircases without the position `j`: `M` falls by one, the step `ξ₀`
(or `η₀`) through `j` is left out, and all vertices and points after `j` move. -/
theorem delete_position {Γ Γ' : Staircase (M + 1) Y} {G G' : Staircase M Y} {j : ℤ} (hj : ∀ a ∈ A, a.1 ≠ j) {ξ₀ η₀ : ℕ}
    (hξ : WestAt Γ ξ₀ j) (hη : WestAt Γ' η₀ j) (hG : ∀ s ≤ M + Y, G s = delPos j (Γ (up ξ₀ s)))
    (hG' : ∀ t ≤ M + Y, G' t = delPos j (Γ' (up η₀ t))) {π π₁ : ℕ → ℕ} (h : IsKernel A Γ Γ' π)
    (h₁ : IsKernel (A.image (delPos j)) G G' π₁) :
    π ξ₀ = η₀ ∧ ∀ ξ, 1 ≤ ξ → ξ ≤ M + Y → π (up ξ₀ ξ) = up η₀ (π₁ ξ) := by
  have e0 := (kernel_west h hξ hj).unique hη
  refine ⟨e0, fun ξ h1 h2 => kernel_collapse (by omega) h h₁ ⟨hξ.1, hξ.2.1⟩ e0 h1 h2 fun t ht => ?_⟩
  obtain ⟨x1, x2, x3, x4⟩ := hξ
  have hk0 : (Γ ξ₀).2 = (Γ (ξ₀ - 1)).2 := by
    have := Γ.diag x2; have := Γ.diag (show ξ₀ - 1 ≤ M + 1 + Y by omega); omega
  -- the vertex before the step
  have hp : G (ξ - 1) = delPos j (Γ (up ξ₀ ξ - 1)) := by
    rw [hG _ (by omega)]
    rcases lt_trichotomy ξ ξ₀ with hl | hl | hl
    · rw [show up ξ₀ (ξ - 1) = ξ - 1 from ite_eq_left (by omega), show up ξ₀ ξ = ξ from ite_eq_left hl]
    · subst hl
      rw [show up ξ (ξ - 1) = ξ - 1 from ite_eq_left (by omega), show up ξ ξ = ξ + 1 from ite_eq_right (by omega),
        Nat.add_sub_cancel]
      unfold delPos
      rw [x3, x4, ite_eq_left le_rfl, ite_eq_right (by omega), hk0]
    · rw [show up ξ₀ (ξ - 1) = ξ - 1 + 1 from ite_eq_right (by omega),
        show up ξ₀ ξ = ξ + 1 from ite_eq_right (by omega), Nat.add_sub_cancel, Nat.sub_add_cancel h1]
  -- and the step is not the one through `j`
  have hside : j ≤ (Γ (up ξ₀ ξ)).1 ↔ j ≤ (Γ (up ξ₀ ξ - 1)).1 := by
    unfold up
    split_ifs with hl
    · have := (Γ.nw (show ξ ≤ ξ₀ - 1 by omega) (by omega)).1
      have := (Γ.nw (show ξ - 1 ≤ ξ₀ - 1 by omega) (by omega)).1
      omega
    · rw [Nat.add_sub_cancel]
      have := (Γ.nw (show ξ₀ ≤ ξ by omega) (by omega)).1
      have := (Γ.nw (show ξ₀ ≤ ξ + 1 by omega) (by omega)).1
      omega
  unfold KM
  rw [hG ξ h2, hp, hG' t ht, ch_delPos hj, ch_delPos hj]
  simp only [hside]
  unfold delPos
  simp only
  ring

end RangeLIS.PaperText
