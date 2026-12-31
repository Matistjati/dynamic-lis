import RangeLIS.Short.LegRectsDefs

/-!
# Static scores of sources, part 2: the steps of one monotone function

**Paper (short proof):** `lem:static-index` (b): "A step by `±1` … is the signed rectangle `[i,p]×[z,h_+]`".

`σ = 1`: a rising function, `σ = -1`: a falling one.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LegRects

open RangeLIS.Steps
open RangeLIS.Curve (Rect Piece rectSum rectSum_append)
open RangeLIS.BelowHalf.Store (Splits)

theorem rectSum_cons (x : Rect) (X : List Rect) (i j : ℤ) : rectSum (x :: X) i j = (if (x.1.r₁ ≤ i ∧ i ≤ x.1.r₂) ∧ x.1.c₁ ≤ j ∧ j ≤ x.1.c₂ then x.2 else 0) + rectSum X i j := by
  simp only [rectSum, List.map_cons, List.sum_cons]

/-- `g` moves on `[l, hi]` by `0` or `σ` in each step, and by `0` or `σ` from `v` to its first value. -/
structure Moves1 (σ : ℤ) (g : ℤ → ℤ) (v l hi : ℤ) : Prop where
  sign : σ = 1 ∨ σ = -1
  first : g l = v ∨ g l = v + σ
  step : ∀ z, l ≤ z → z < hi → g (z + 1) = g z ∨ g (z + 1) = g z + σ

/-- **The steps**: signs `σ`, their number is the variation, and their sum is the function. -/
theorem stepsT_spec {σ : ℤ} {g : ℤ → ℤ} {i i₁ c₁ hi : ℤ} (hi' : hi ≤ c₁) : ∀ (R : List Piece) (v l : ℤ), Splits g hi l R → l ≤ hi → Moves1 σ g v l hi →
    let s := stepsT i i₁ c₁ v R
    (∀ x ∈ s.val, (x.1.r₁ = i ∧ x.1.r₂ = i₁ ∧ x.1.c₂ = c₁) ∧ (l ≤ x.1.c₁ ∧ x.1.c₁ ≤ hi) ∧ x.2 = σ) ∧
      (s.val.length : ℤ) = σ * (g hi - v) ∧ s.cost = R.length + 1 ∧
      ∀ p z, z ≤ c₁ → rectSum s.val p z = if (i ≤ p ∧ p ≤ i₁) ∧ l ≤ z then g (min z hi) - v else 0
  | [], v, l, h, hl, _ => by simp only [Splits] at h; omega
  | x :: R, v, l, ⟨⟨h1, h2, h3⟩, h4, h5⟩, hl, m => by
    intro s
    have e0 : g l = x.2.2 := h4 l le_rfl h2
    -- the rest
    have rest : (∀ y ∈ (stepsT i i₁ c₁ x.2.2 R).val, (y.1.r₁ = i ∧ y.1.r₂ = i₁ ∧ y.1.c₂ = c₁) ∧ (l ≤ y.1.c₁ ∧ y.1.c₁ ≤ hi) ∧ y.2 = σ) ∧
        ((stepsT i i₁ c₁ x.2.2 R).val.length : ℤ) = σ * (g hi - x.2.2) ∧ (stepsT i i₁ c₁ x.2.2 R).cost = R.length + 1 ∧
        ∀ p z, z ≤ c₁ → rectSum (stepsT i i₁ c₁ x.2.2 R).val p z = if (i ≤ p ∧ p ≤ i₁) ∧ l ≤ z then g (min z hi) - x.2.2 else 0 := by
      by_cases e : x.2.1 + 1 ≤ hi
      · obtain ⟨a1, a2, a3, a4⟩ := stepsT_spec hi' R x.2.2 (x.2.1 + 1) h5 e ⟨m.sign, by
          have := m.step x.2.1 h2 (by omega); rwa [h4 x.2.1 h2 le_rfl] at this, fun z b1 b2 => m.step z (by omega) b2⟩
        refine ⟨fun y hy => ?_, a2, a3, fun p z hz => ?_⟩
        · obtain ⟨b1, b2, b3⟩ := a1 y hy; exact ⟨b1, by omega, b3⟩
        · rw [a4 p z hz]
          by_cases c : x.2.1 + 1 ≤ z
          · have c' : l ≤ z := by omega
            simp only [c, c', and_true]
          · by_cases c' : l ≤ z
            · have : g (min z hi) = x.2.2 := by rw [min_eq_left (by omega)]; exact h4 z c' (by omega)
              simp [c, c', this]
            · simp [c, c']
      · have e' : R = [] := by
          cases R with
          | nil => rfl
          | cons y R => have := h5.1; omega
        subst e'
        have hh : x.2.1 = hi := by omega
        have e1 : g hi = x.2.2 := h4 hi hl (by omega)
        refine ⟨by simp [stepsT], by simp [stepsT, e1], rfl, fun p z hz => ?_⟩
        have : rectSum (stepsT i i₁ c₁ x.2.2 []).val p z = 0 := rfl
        rw [this]
        by_cases c' : l ≤ z
        · have : g (min z hi) = x.2.2 := h4 _ (by omega) (by omega)
          simp [this]
        · simp [c']
    obtain ⟨a1, a2, a3, a4⟩ := rest
    have ev : s.val = if x.2.2 = v then (stepsT i i₁ c₁ x.2.2 R).val else (⟨i, i₁, x.1, c₁⟩, x.2.2 - v) :: (stepsT i i₁ c₁ x.2.2 R).val := by
      simp only [s, stepsT, val_bind]; split_ifs <;> rfl
    have ec : s.cost = (x :: R).length + 1 := by
      simp only [s, stepsT, cost_bind, cost_tick, a3, List.length_cons]; split_ifs <;> simp only [cost_pure] <;> omega
    by_cases c : x.2.2 = v
    · rw [if_pos c] at ev
      rw [ev]; rw [c] at a2 a4 a1 ⊢
      exact ⟨a1, a2, ec, a4⟩
    · rw [if_neg c] at ev
      have j : x.2.2 - v = σ := by rcases m.first with f | f <;> omega
      have sq : σ * σ = 1 := by rcases m.sign with f | f <;> simp [f]
      rw [ev]
      refine ⟨List.forall_mem_cons.2 ⟨⟨⟨rfl, rfl, rfl⟩, by dsimp only; omega, j⟩, a1⟩, ?_, ec, fun p z hz => ?_⟩
      · rw [List.length_cons]; push_cast; rw [a2]
        have : g hi - v = (g hi - x.2.2) + σ := by omega
        rw [this, mul_add, sq]
      · rw [rectSum_cons, a4 p z hz]
        dsimp only
        rw [h1]
        by_cases q : i ≤ p ∧ p ≤ i₁ <;> by_cases q' : l ≤ z <;> simp [q, q', hz]

end RangeLIS.Short.LegRects
