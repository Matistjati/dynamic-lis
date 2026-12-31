module

public import RangeLIS.BelowHalf.RouteDuoGood

/-!
# Marks on two levels: one phase

* `pushInner_spec`: the inner family of the main piece with the point gets the point, and its waves are the changes at the end of this piece for the marks inside (`Changes`).
* **`Duo.push_spec`**: both levels are right after a phase, all pieces are young again, and the steps with `Duo.debt` as potential.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}
  {x₀ X lo hi : ℤ} {N N' : Past} {𝓕 : Set Frame} {ps Z Z' : List Point}

/-- One family pays for its phase. -/
theorem Level.push (G : K.Good V cov n T κ) {z : Point} {up : Bool} (W : World cov n T x₀ X lo hi N 𝓕 Z) (W' : World cov n T x₀ X lo hi N' 𝓕 Z') (hN : Passes 𝓕 z N N')
    (hκ : 2 * lg n + 3 ≤ κ) (hr : ps.length ≤ T) (ht : Turns up z Z Z') (hy : lo < z.2 ∧ z.2 ≤ hi) {a b : ℤ} (hab : x₀ ≤ a ∧ a ≤ b ∧ b ≤ X) (hx : a < z.1 ∧ z.1 ≤ b)
    {F : Family ρ γ ν} (H : Level V n T lo hi N 𝓕 ps Z a b F) (hY : ∀ s ∈ F.slabs, s.age < T) {h : ℕ} (hS : F.lines.length < h ∧ F.slabs.length ≤ h) :
    let r := F.push K T z up []
    Level V n T lo hi N' 𝓕 ps Z' a b r.val.1 ∧ Changes hi b Z Z' (inside a b ps) r.val.2 ∧ (∀ s ∈ r.val.1.slabs, s.age < T) ∧ (r.val.1.lines.length < h ∧ r.val.1.slabs.length ≤ h) ∧
      r.cost * T + r.val.1.debt κ T ≤ 5 * κ * (T + h * (h + 1)) * T + fresh κ T h h + F.debt κ T := by
  intro r
  have hl : F.lines.length = (inside a b ps).length := by rw [← H.is.srcs, List.length_map]
  have none : ∀ s ∈ F.slabs, inside s.a s.b (inside a b ps) = [] := fun s hs => List.filter_eq_nil_iff.2 fun p hp => by
    have := H.cut s hs p (List.mem_filter.1 hp).1
    simpa using this
  obtain ⟨a1, a2, a3, a4, a5⟩ := Family.push_spec G (W.sub hab) (W'.sub hab) hN.sub hκ H.is hY (hl ▸ (hl ▸ (List.length_filter_le _ _).trans hr)) (turns_box ⟨a, b, lo, hi⟩ ht hx hy) hx hy
    (es := []) fun s hs _ _ => by rw [none s hs]; exact List.Forall₂.nil
  have hl' : r.val.1.lines.length = F.lines.length := by rw [hl, ← a1.srcs, List.length_map]
  refine ⟨⟨a1, all_cols (P := fun u v => ∀ p ∈ ps, ¬ (u < p.1 ∧ p.1 < v)) (push_cols F z up []) H.cut⟩, ?_, a2, ⟨by rw [hl']; exact hS.1, by rw [a3]; exact hS.2⟩, ?_⟩
  · refine a4.of_box (fun z hz => (W.good.inside z hz).2) (fun z hz => (W'.good.inside z hz).2) fun p hp => ?_
    have : a < p.1 ∧ p.1 < b := by simpa using (List.mem_filter.1 hp).2
    exact this.1.le
  · have inc : (F.lines.length + 1) * (F.slabs.length + 1) ≤ h * (h + 1) := Nat.mul_le_mul hS.1 (by omega)
    have fr : fresh κ T F.lines.length F.slabs.length ≤ fresh κ T h h := by
      unfold fresh
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (inc.trans (Nat.mul_le_mul_right _ (Nat.le_succ h))) _)
    rw [← hl] at a5
    change r.cost * T + _ * ages r.val.1.slabs ≤ _ at a5
    change r.val.1.slabs.length = _ at a3
    unfold Family.debt
    rw [hl', a3]
    have b1 : 5 * κ * (T + (F.lines.length + 1) * (F.slabs.length + 1)) * T ≤ 5 * κ * (T + h * (h + 1)) * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left inc _))
    rw [Nat.mul_add (fresh κ T F.lines.length F.slabs.length), Nat.mul_one] at a5
    omega

/-- **The point in its inner family.** -/
theorem pushInner_spec (G : K.Good V cov n T κ) {z : Point} {up : Bool} (W : World cov n T x₀ X lo hi N 𝓕 Z) (W' : World cov n T x₀ X lo hi N' 𝓕 Z') (hN : Passes 𝓕 z N N')
    (hκ : 2 * lg n + 3 ≤ κ) (hr : ps.length ≤ T) (ht : Turns up z Z Z') (hX : z.1 ≤ X) (hy : lo < z.2 ∧ z.2 ≤ hi) {h : ℕ} :
    ∀ (ss : List (Slab γ)) (Fs : List (Family ρ γ ν)) (x : ℤ), x₀ ≤ x → Path x ss X → x < z.1 → Match (fun s F => Level V n T lo hi N 𝓕 ps Z s.a s.b F) ss Fs →
    (∀ F ∈ Fs, ∀ s ∈ F.slabs, s.age < T) → (∀ F ∈ Fs, F.lines.length < h ∧ F.slabs.length ≤ h) → let r := pushInner K T z up ss Fs
    Match (fun s F => Level V n T lo hi N' 𝓕 ps Z' s.a s.b F) ss r.val.1 ∧ (∀ s ∈ ss, s.a < z.1 → z.1 ≤ s.b → Changes hi s.b Z Z' (inside s.a s.b ps) r.val.2) ∧
      (∀ F ∈ r.val.1, ∀ s ∈ F.slabs, s.age < T) ∧ (∀ F ∈ r.val.1, F.lines.length < h ∧ F.slabs.length ≤ h) ∧
      r.cost * T + (r.val.1.map (Family.debt κ T)).sum ≤ (5 * κ * (T + h * (h + 1)) + ss.length) * T + fresh κ T h h + (Fs.map (Family.debt κ T)).sum
  | [], _, x, _, hP, hx, _, _, _ => absurd hP (by simp only [Path]; omega)
  | s :: ss, _, x, h0, hP, hx, .cons (b := F) (l₂ := Fs) h1 h2, hY, hS => by
    have hb := hP.between s (by simp)
    have h0' : x₀ ≤ s.a := h0.trans hb.1
    by_cases c : s.b < z.1
    · obtain ⟨a1, a2, a3, a4, a5⟩ := pushInner_spec G W W' hN hκ hr ht hX hy (h := h) ss Fs s.b (h0'.trans hb.2.1.le) hP.2 c h2 (fun F hF => hY F (by simp [hF])) fun F hF => hS F (by simp [hF])
      simp only [pushInner, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨.cons (h1.off hN (fun e => ?_) (turns_box_off _ ht (Or.inr c))) a1, fun t ht' t1 t2 => ?_, fun E hE => ?_, fun E hE => ?_, by nlinarith⟩
      · have := e.1.2; exact absurd c (not_lt.2 this)
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · omega
        · exact a2 t ht' t1 t2
      · rcases List.mem_cons.1 hE with rfl | hE
        exacts [hY _ (by simp), a3 E hE]
      · rcases List.mem_cons.1 hE with rfl | hE
        exacts [hS _ (by simp), a4 E hE]
    · have hz : s.a < z.1 ∧ z.1 ≤ s.b := ⟨by rw [hP.1.1]; exact hx, not_lt.1 c⟩
      obtain ⟨b1, b2, b3, b4, b5⟩ := h1.push G W W' hN hκ hr ht hy ⟨h0', hb.2.1.le, hb.2.2⟩ hz (hY F (by simp)) (hS F (by simp))
      simp only [pushInner, c, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨.cons b1 (match_mem h2 fun t E ht' _ h => h.off hN (fun e => ?_) (turns_box_off _ ht (Or.inl ?_))), fun t ht' t1 t2 => ?_, fun E hE => ?_, fun E hE => ?_, by nlinarith⟩
      · have := (hP.2.between t ht').1; have := e.1.1; change t.a < z.1 at this; omega
      · exact hz.2.trans (hP.2.between t ht').1
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · exact b2
        · have := (hP.2.between t ht').1; omega
      · rcases List.mem_cons.1 hE with rfl | hE
        exacts [b3, hY E (by simp [hE])]
      · rcases List.mem_cons.1 hE with rfl | hE
        exacts [b4, hS E (by simp [hE])]

/-- **One phase on both levels.** -/
theorem Duo.push_spec (G : K.Good V cov n T κ) {z : Point} {up : Bool} (W : World cov n T x₀ X lo hi N 𝓕 Z) (W' : World cov n T x₀ X lo hi N' 𝓕 Z') (hN : Passes 𝓕 z N N')
    (hκ : 2 * lg n + 3 ≤ κ) {D : Duo ρ γ ν} {h : ℕ} (H : D.Is V n T x₀ X lo hi N 𝓕 ps Z) (hY : D.Young T) (hS : D.Small h) (hr : ps.length ≤ T) (ht : Turns up z Z Z')
    (hx : x₀ < z.1 ∧ z.1 ≤ X) (hy : lo < z.2 ∧ z.2 ≤ hi) : let r := D.push K T z up
    r.val.Is V n T x₀ X lo hi N' 𝓕 ps Z' ∧ r.val.Young T ∧ r.val.Small h ∧ r.val.main.slabs.length = D.main.slabs.length ∧
      r.cost * T + r.val.debt κ T ≤ 11 * κ * (T + (ps.length + 1) * (D.main.slabs.length + 1) + h * (h + 1)) * T + fresh κ T ps.length D.main.slabs.length + fresh κ T h h + D.debt κ T := by
  intro r
  obtain ⟨a1, a2, a3, a4, a5⟩ := pushInner_spec G W W' hN hκ hr ht hx.2 hy (h := h) D.main.slabs D.inner x₀ le_rfl H.main.path hx.1 H.inner hY.2 hS
  obtain ⟨b1, b2, b3, -, b5⟩ := Family.push_spec G W W' hN hκ H.main hY.1 hr ht hx hy a2
  have hl : D.main.lines.length = ps.length := by rw [← H.main.srcs, List.length_map]
  have hl' : (D.main.push K T z up (pushInner K T z up D.main.slabs D.inner).val.2).val.1.lines.length = ps.length := by rw [← b1.srcs, List.length_map]
  have hv : r.val = ⟨(D.main.push K T z up (pushInner K T z up D.main.slabs D.inner).val.2).val.1, (pushInner K T z up D.main.slabs D.inner).val.1⟩ := rfl
  have hc : r.cost = (pushInner K T z up D.main.slabs D.inner).cost + (D.main.push K T z up (pushInner K T z up D.main.slabs D.inner).val.2).cost := by
    simp only [r, Duo.push, cost_bind, cost_pure, add_zero]
  rw [hv, hc]
  refine ⟨⟨b1, ?_⟩, ⟨b2, a3⟩, a4, b3, ?_⟩
  · exact match_cols.2 (by rw [push_cols]; exact match_cols.1 a1)
  · have k1 := G.pos.1
    unfold Duo.debt Family.debt at *
    rw [hl, hl', b3]
    simp only at a5 ⊢
    generalize (pushInner K T z up D.main.slabs D.inner).cost = c₁ at *
    generalize (D.main.push K T z up (pushInner K T z up D.main.slabs D.inner).val.2).cost = c₂ at *
    generalize D.main.slabs.length = g at *
    have e1 : g ≤ κ * (T + (ps.length + 1) * (g + 1) + h * (h + 1)) := by nlinarith [Nat.zero_le (ps.length * g), Nat.mul_le_mul k1 (le_refl (T + (ps.length + 1) * (g + 1) + h * (h + 1)))]
    have e2 : (5 * κ * (T + h * (h + 1)) + g) * T + 5 * κ * (T + (ps.length + 1) * (g + 1)) * T ≤ 11 * κ * (T + (ps.length + 1) * (g + 1) + h * (h + 1)) * T := by
      rw [← Nat.add_mul]
      refine Nat.mul_le_mul_right _ ?_
      nlinarith [Nat.zero_le (κ * (h * (h + 1))), Nat.zero_le (κ * ((ps.length + 1) * (g + 1)))]
    rw [Nat.mul_add (fresh κ T ps.length g), Nat.mul_one] at b5
    rw [Nat.add_mul c₁]
    omega

end RangeLIS.BelowHalf.Route
