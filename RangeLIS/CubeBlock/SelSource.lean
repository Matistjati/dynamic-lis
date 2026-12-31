module

public import RangeLIS.CubeBlock.SelProbe

/-!
# The shared selector: the scores of one source change by a constant on an interval of rows

`shift_does`: only the stretches with an end of the interval inside are entered, two for each level. A stretch without one is shifted as a whole or
not at all, so its tests are unchanged. In the others the entry of this source is found anew by a search in the columns, with its own scores
only: the other sources may still see the grid before the change, and no comparison between sources is made.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type} {S S' : Shelf} {n κ : ℕ} {o : Eyes} {g : Base} {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price}

/-- The scores of source `i₀` changed by `δ` on the rows `a₀ … b₀`, and nothing else. -/
structure Shifted (S' S : Shelf) (i₀ : ℕ) (a₀ b₀ δ : ℤ) : Prop where
  same : Same S' S
  Z : S'.Z = S.Z
  f : ∀ j w, S.f j w = S'.f j w + if j = i₀ ∧ a₀ ≤ w ∧ w ≤ b₀ then δ else 0

theorem Shifted.val {i₀ : ℕ} {a₀ b₀ δ : ℤ} (h : Shifted S' S i₀ a₀ b₀ δ) (j : ℕ) (w t : ℤ) :
    K5.val S j w t = K5.val S' j w t + if j = i₀ ∧ a₀ ≤ w ∧ w ≤ b₀ then δ else 0 := by
  simp only [K5.val, h.f, h.same.P, h.same.Q, h.Z]; ring

theorem hot_iff (x y a b : ℤ) : hot x y a b = true ↔ 1 ≤ ends x y a b := by
  simp only [hot, decide_eq_true_eq, ends]; split_ifs <;> omega

theorem Shifted.still {i₀ : ℕ} {a₀ b₀ δ a b : ℤ} (h : Shifted S' S i₀ a₀ b₀ δ) (hc : ¬ hot (a₀ - 1) b₀ a b = true) : Still S' S a b := by
  simp only [hot, decide_eq_true_eq] at hc
  refine ⟨fun e _ _ h1 => by rwa [← h.Z], fun i p t w w' _ _ h1 h2 h3 _ => ?_⟩
  rw [h.val, h.val]
  split_ifs <;> omega

/-- The steps of one fork. -/
def shiftC (PM : Price) (n κ : ℕ) : ℕ := frameC n κ + turn PM n (2 * envC PM n κ) + 3

theorem shift_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) {i₀ : ℕ} {a₀ b₀ δ : ℤ}
    (h : Shifted S' S i₀ a₀ b₀ δ) (hi₀ : i₀ < S.src.length) : ∀ (T : Node μ) (k : ℕ) (a b : ℤ), Ok S' (invM g.N) T a b → -S.X ≤ a → a ≤ b → b ≤ S.Y →
      b - a < 2 ^ k → Does (shift M o g i₀ (a₀ - 1) b₀ T a b) (k * ends (a₀ - 1) b₀ a b * shiftC PM g.N κ + 1) fun T' => Ok S (invM g.N) T' a b
  | .flat, k, a, b, hT, _, _, _, _ => by
    refine Does.le (c := 1 + 0) (Does.tick (Does.ret fun e h1 h2 => ?_)) (by omega)
    have := hT e h1 h2
    rwa [h.same.P, h.same.Z₀, h.Z] at this
  | .fork θ l r, k, a, b, hT, ha, hab, hb, hk => by
    by_cases hc : hot (a₀ - 1) b₀ a b = true
    swap
    · refine Does.le (c := 1 + 0) (Does.tick ?_) (by omega)
      rw [ite_eq_right hc]
      exact Does.ret (Ok.still h.same _ _ _ hT (h.still hc))
    obtain ⟨h1, h2, h3, F, h4, h5⟩ := hT
    obtain ⟨j, rfl, k1, k2, m1, m2⟩ := halve h1 hk
    have e1 := shift_does hU hM hK hL h hi₀ l j _ _ h2 ha m1 (by omega) k1
    have e2 := shift_does hU hM hK hL h hi₀ r j _ _ h3 (by omega) m2 hb k2
    have hd := ends_split (a₀ - 1) b₀ m1 m2
    have hp := (hot_iff _ _ _ _).1 hc
    have hn := hU.many
    have hw := hU.wide
    -- the other sources keep their entries
    have other : ∀ (i : ℕ) p t, i ≠ i₀ → S.src[i]? = some p → IsV S.X S.Y t → Sees S p t a b → (F i ≤ t ↔ Wins S i t a b) := by
      intro i p t hne hi ht hs
      rw [h5 i p t (by rw [h.same.src]; exact hi) (by rw [h.same.X, h.same.Y]; exact ht) (h.same.sees.2 hs)]
      exact wins_congr fun w w' _ _ _ => by rw [h.val, h.val]; simp [hne]
    apply Does.le
    · apply Does.tick
      rw [ite_eq_left hc]
      step e1 with l' okl
      step e2 with r' okr
      apply frame_does hU ha hab hb
      intro I J hF
      refine Does.ite (c := turn PM g.N (2 * envC PM g.N κ)) (d := 0) (fun hIJ => ?_) fun hIJ => Does.ret ⟨h1, okl, okr, F, h4, ?_⟩
      · obtain ⟨⟨i1, i2⟩, hJ⟩ := hIJ
        have hj₀ := hF.j₀; have hj₁ := hF.j₁
        have hf := first_does (N := g.N) (p := fun t => wins M o l' r' a b i₀ t) (G := fun t => WinsZ S a b i₀ t) (by omega) (by omega)
          (fun t => hF.decides hU hM hK ⟨h1, okl, okr⟩ ha hb i₀ t i1 i2) (fun t t' => hF.upCol hL hU.good ha hb i₀ t t' i1 i2)
        apply Does.le
        · step hf with t₀ ⟨_, _, t3⟩
          refine Does.out ((set_does hM h4 (lo := i₀) (hi := i₀) t₀ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).imp
            fun θ' hθ => ⟨h1, okl, okr, _, hθ, fun i p t hi ht hs => ?_⟩)
          by_cases hne : i = i₀
          · subst hne
            rw [put_in le_rfl le_rfl]
            have := ((hF.iff i p t hi ht).1 hs).2
            have := t3 t this.1 this.2
            rwa [WinsZ, Int.toNat_natCast] at this
          · rw [put_out (by omega)]
            exact other i p t hne hi ht hs
        · simp only [turn]; omega
      · intro i p t hi ht hs
        by_cases hne : i = i₀
        · subst hne
          have := (hF.iff i p t hi ht).1 hs
          exact absurd ⟨this.1, this.2.1.trans this.2.2⟩ hIJ
        · exact other i p t hne hi ht hs
    · rw [Nat.max_zero]
      generalize ends (a₀ - 1) b₀ a b = c at *
      generalize ends (a₀ - 1) b₀ a ((a + b) / 2) = u at *
      generalize ends (a₀ - 1) b₀ ((a + b) / 2 + 1) b = v at *
      have t1 : j * u * shiftC PM g.N κ + j * v * shiftC PM g.N κ ≤ j * c * shiftC PM g.N κ := by
        rw [← Nat.add_mul, ← Nat.mul_add]; gcongr
      have t2 : (j + 1) * c * shiftC PM g.N κ = j * c * shiftC PM g.N κ + c * shiftC PM g.N κ := by ring
      have t3 : shiftC PM g.N κ ≤ c * shiftC PM g.N κ := Nat.le_mul_of_pos_left _ hp
      have t4 : shiftC PM g.N κ = frameC g.N κ + turn PM g.N (2 * envC PM g.N κ) + 3 := rfl
      omega

end DynLIS.CubeBlock.K5
