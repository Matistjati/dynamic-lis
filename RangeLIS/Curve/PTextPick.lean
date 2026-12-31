import RangeLIS.PaperText.PLayer

/-!
# The text in Lean, §8: lem:pick, with `k_* = ⌈Λ/S⌉` and (eq:pick-time)

**Paper:** `lem:pick`.

`Below.lem_layer` is the lemma for one layer, for any bound `H` of the length and any `k_*` (`q.D`).  Here `H = 2Λ` comes from "at most `δΛ` events concern the rectangle", and the second half of the lemma is added.  A direct read costs `κ` steps; `δ = 1/M`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.PaperText.Below
open RangeLIS.PaperText (E.Pt)
open RangeLIS.PaperText.E (len History pivList)
open DynLIS.CubeOuter (lg)

/-- "With `k_* = ⌈Λ/S⌉` a query takes `≲ 1 + min(Λ/S, m_*/Λ) ≤ 1 + √(m_*/S)`": the first bound, from (eq:pivots) `W Λ ≤ M m_*`. -/
theorem pick_first {S M Λ m W D : ℕ} (hS : 1 ≤ S) (hM : 1 ≤ M) (hΛ : 1 ≤ Λ) (hD : D = ⌈(Λ : ℝ) / S⌉₊) (hW : W * Λ ≤ M * m) :
    ((1 + min D W : ℕ) : ℝ) ≤ 2 * M * (1 + min ((Λ : ℝ) / S) ((m : ℝ) / Λ)) := by
  have s0 : (0 : ℝ) < S := by exact_mod_cast hS
  have l0 : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  have m1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a : (D : ℝ) ≤ Λ / S + 1 := by rw [hD]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have b : (W : ℝ) ≤ M * (m / Λ) := by
    rw [← mul_div_assoc, le_div_iff₀ l0]; exact_mod_cast hW
  have p : (0 : ℝ) ≤ Λ / S := by positivity
  have q : (0 : ℝ) ≤ m / Λ := by positivity
  push_cast
  rcases le_total ((Λ : ℝ) / S) (m / Λ) with h | h
  · rw [min_eq_left h]; have := min_le_left (D : ℝ) W; nlinarith
  · rw [min_eq_right h]; have := min_le_right (D : ℝ) W; nlinarith

/-- "the second one holds because the smaller of two numbers is at most the root of their product" -/
theorem pick_second {S Λ m : ℕ} (hΛ : 1 ≤ Λ) : min ((Λ : ℝ) / S) ((m : ℝ) / Λ) ≤ √((m : ℝ) / S) := by
  have l0 : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  have p : (0 : ℝ) ≤ Λ / S := by positivity
  have q : (0 : ℝ) ≤ m / Λ := by positivity
  apply Real.le_sqrt_of_sq_le
  calc min ((Λ : ℝ) / S) (m / Λ) ^ 2 = min ((Λ : ℝ) / S) (m / Λ) * min ((Λ : ℝ) / S) (m / Λ) := sq _
    _ ≤ Λ / S * (m / Λ) := mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min p q) p
    _ = m / S := by field_simp

/-- **lem:pick.** "Let a high rectangle of lem:small have `W` pivots in a layer, length `Λ` and `m_*` points in its span at birth. For every integer `k_* ≥ 1` there is a structure for the life of the rectangle in lem:small, that is, for at most `δΛ` events that concern it. It finds the largest offer of the layer for any
pair of the rectangle, or that there is none, in `≲ 1 + min(k_*, W)` time. It is built in `≲ 1 + W + Λ` time, and an event that concerns the rectangle takes `≲ 1 + W + Λ/k_*` time, averaged over every initial part of its life. With `k_* = ⌈Λ/S⌉` a query takes `≲ 1 + min(Λ/S, m_*/Λ) ≤ 1 + √(m_*/S)` time, and an event `≲ S`."
`P t`: the points of the span `(a,b] × (x₁,z₂]` after `t` events that concern it; `L`, `s`, `rep`: the direct reads of the legs, their states and the intervals that change, as lem:small gives them ("the time for the legs themselves is not included").  `M` is `≲ 1` and is written out. -/
theorem lem_pick : ∃ c e : ℕ, ∀ (σ : Type) (q : PickBox) (L : PickLegs σ) (κ M S : ℕ) (a b : ℤ) (W T : ℕ) (p : ℤ → E.Pt) (P : ℕ → Finset E.Pt) (s : ℕ → σ) (rep : ℕ → PickReport),
    PickLayer q a b W p → 1 ≤ M → History a b q.x1 q.z2 T T P → let Λ := len (P 0)
    1 ≤ Λ → M * T ≤ Λ → (∀ t ≤ T, PickReads L κ q a b W p (s t) (P t)) → (∀ t < T, PickChanged q a b W p (rep t) (P t) (P (t + 1))) →
    let U := c * lg q.n ^ e * (κ + 1)
    (pickT.build q L (pivList W p) (s 0)).cost ≤ U * (1 + W + Λ) ∧
    (∀ t ≤ T, (pickRunAt q L W p s rep t).cost ≤ U * (t * (1 + W + Λ / q.D)) ∧
      ∀ x z, q.x1 ≤ x → x ≤ q.x2 → q.z1 ≤ z → z ≤ q.z2 → let r := pickT.read q L (pickRunAt q L W p s rep t).val x z
        PickAnswer a b W p (P t) x z r.val ∧ r.cost ≤ U * (1 + min q.D W)) ∧
    (1 ≤ S → q.D = ⌈(Λ : ℝ) / S⌉₊ → let m := (P 0).card
      S ≤ 2 * Λ → m ≤ 2 * S ^ 2 → W * Λ ≤ M * m → ∀ t ≤ T, (pickRunAt q L W p s rep t).cost ≤ U * (t * (6 * M * S)) ∧
        ∀ x z, q.x1 ≤ x → x ≤ q.x2 → q.z1 ≤ z → z ≤ q.z2 → let r := pickT.read q L (pickRunAt q L W p s rep t).val x z
          (r.cost : ℝ) ≤ U * (2 * M * (1 + min ((Λ : ℝ) / S) ((m : ℝ) / Λ))) ∧ (r.cost : ℝ) ≤ U * (2 * M * (1 + √((m : ℝ) / S)))) := by
  obtain ⟨c, e, h⟩ := lem_layer
  refine ⟨3 * c, e, ?_⟩
  intro σ q L κ M S a b W T p P s rep hq hM hP Λ hΛ hT hs hr U
  have TΛ : T ≤ Λ := (Nat.le_mul_of_pos_left _ hM).trans hT
  have pts : ∀ t ≤ T, PickPts q a b (2 * Λ) (P t) := fun t ht => ⟨hP.rect t ht, hP.one t ht, (hP.len_le t ht).trans (by show Λ + t ≤ _; omega)⟩
  obtain ⟨b1, b2⟩ := h σ q L κ a b W (2 * Λ) T p P s rep hq pts hP.step hs hr
  obtain ⟨u, hu⟩ : ∃ u, u = c * lg q.n ^ e * (κ + 1) := ⟨_, rfl⟩
  have eU : U = 3 * u := by rw [hu]; show 3 * c * lg q.n ^ e * (κ + 1) = _; ring
  simp only [← hu] at b1 b2
  have D1 := hq.period
  have half : 2 * Λ / q.D ≤ 2 * (Λ / q.D) + 1 := by
    have := Nat.lt_div_mul_add (a := Λ) D1
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul D1).2 (show 2 * Λ < (2 * (Λ / q.D) + 1 + 1) * q.D from ?_))
    calc 2 * Λ < 2 * (Λ / q.D * q.D + q.D) := by omega
      _ = _ := by ring
  have main : ∀ t ≤ T, (pickRunAt q L W p s rep t).cost ≤ U * (t * (1 + W + Λ / q.D)) := fun t ht => by
    refine ((b2 t ht).1).trans ?_
    calc u * (t * (1 + W + 2 * Λ / q.D)) ≤ u * (t * (3 * (1 + W + Λ / q.D))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [eU]; ring
  have read : ∀ t ≤ T, ∀ x z, q.x1 ≤ x → x ≤ q.x2 → q.z1 ≤ z → z ≤ q.z2 → let r := pickT.read q L (pickRunAt q L W p s rep t).val x z
      PickAnswer a b W p (P t) x z r.val ∧ r.cost ≤ U * (1 + min q.D W) := fun t ht x z x1 x2 z1 z2 => by
    obtain ⟨r1, r2⟩ := (b2 t ht).2 x z x1 x2 z1 z2
    exact ⟨r1, r2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  refine ⟨b1.trans ?_, fun t ht => ⟨main t ht, read t ht⟩, ?_⟩
  · calc u * (1 + W + 2 * Λ) ≤ u * (3 * (1 + W + Λ)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [eU]; ring
  intro hS hD m hΛS hm hW t ht
  refine ⟨(main t ht).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)), fun x z x1 x2 z1 z2 => ?_⟩
  · -- `W ≤ 4 M S` and `Λ / k_* ≤ S`
    have w : W ≤ 4 * M * S := by
      have : W * S ≤ 4 * M * S * S := by
        calc W * S ≤ W * (2 * Λ) := Nat.mul_le_mul_left _ hΛS
          _ = 2 * (W * Λ) := by ring
          _ ≤ 2 * (M * (2 * S ^ 2)) := Nat.mul_le_mul_left _ (hW.trans (Nat.mul_le_mul_left _ hm))
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have d : Λ / q.D ≤ S := by
      have s0 : (0 : ℝ) < S := by exact_mod_cast hS
      have := Nat.le_ceil ((Λ : ℝ) / S)
      rw [← hD, div_le_iff₀ s0] at this
      exact Nat.div_le_of_le_mul (by exact_mod_cast this)
    have ms : 1 ≤ M * S := Nat.mul_pos hM hS
    have ms' : S ≤ M * S := Nat.le_mul_of_pos_left _ hM
    have e1 : 4 * M * S = 4 * (M * S) := by ring
    have e2 : 6 * M * S = 6 * (M * S) := by ring
    omega
  · have r2 := (Nat.cast_le (α := ℝ)).2 (read t ht x z x1 x2 z1 z2).2
    rw [Nat.cast_mul] at r2
    have f := pick_first hS hM hΛ hD hW
    have g := pick_second (S := S) (m := m) hΛ
    have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    refine ⟨r2.trans (mul_le_mul_of_nonneg_left f u0), r2.trans (mul_le_mul_of_nonneg_left (f.trans ?_) u0)⟩
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RangeLIS.Curve.Text
