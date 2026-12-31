import RangeLIS.Curve.DTail
import RangeLIS.Curve.DBins

/-!
# Letter D: B3 for all cases at once, against an adversary that sees only the answers

**Paper:** `lem:dense`.  `all_dense` belongs to `lem:dense`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Sample

open Finset RangeLIS.PaperText.Below RangeLIS.BelowHalf

/-- A cell in use together with a pair for which (22) holds; only finitely many of them are in the grid (`Below.cases`, "at most `2^((2B₀+9)L)` cases"). -/
def applies (M X n : ℕ) (P : Finset Pt) (es : List Ev) : Case → Prop
  | ((g, d₀, d), (a, b), (x₁, z₂, x, j)) => Use.Ok M X n P es ⟨g, d₀, d, a, b, x₁, z₂⟩ ∧ x₁ ≤ x ∧ x ≤ j ∧ j ≤ z₂ ∧
      M * tr (ptsAt X n P es g d₀) a b x₁ z₂ ≤ M * tr (ptsAt X n P es g d₀) a b x j + 2 * tr (ptsAt X n P es g d₀) a b x₁ z₂

/-- The number of layers without a contact, in a case. -/
def lack {Q : ℕ} (M X n : ℕ) (P : Finset Pt) (es : List Ev) (χ : Fin Q → ℕ) : Case → ℕ
  | ((g, d₀, d), (a, b), (x₁, z₂, x, j)) => missing M χ (ptsAt X n P es g d₀) (ptsAt X n P es g d) a b x₁ z₂ x j

/-- "No selected cell, clock, pivot, list or path has to be fixed in advance": if no case fails, the sample is dense. -/
theorem dense_of_cases {Q M L X n : ℕ} {P : Finset Pt} {es : List Ev} {χ : Fin Q → ℕ} (h : ¬ ∃ c ∈ cases X n es.length, applies M X n P es c ∧ Q ≤ L ^ 3 * lack M X n P es χ c) : AllDense M L X n P es χ := by
  intro u hu x j h1 h2 h3 loss
  by_contra hq
  refine h ⟨((u.g, u.d₀, u.d), (u.a, u.b), (u.x₁, u.z₂, x, j)), ?_, ⟨hu, h1, h2, h3, loss⟩, not_lt.1 hq⟩
  have hd := hu.dates
  have hs := hu.slab
  have hr := hu.span
  simp only [cases, mem_product, mem_univ, mem_range, mem_Icc, true_and]
  refine ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

variable {Op Ans : Type}

/-- **B3.**  The adversary `adv` is fixed before the draw and sees only answers; the true history of its first `t ≤ n^B` operations has the events `W.events adv t`, those inside an operation of the file included.
With probability at least `1 - n^(-B)` the sample is dense at every date, for all slabs, all spans, both orientations at once. -/
theorem all_dense (B n X : ℕ) (hn : 1 ≤ n) (hX : X ≤ 12 * n) (W : World Op Ans) (hW : W.Ok X) (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ : Omega (draws B n) (bits n) | AllDense (bins n) (bits n) X n (W.pts W.init) (W.events adv t) (num χ)} := by
  classical
  obtain ⟨h1, -, h3⟩ := hW.hist (adv := adv) t
  set P := W.pts W.init
  set es := W.events adv t
  have hP : OneEach P := hW.one
  have hM : es.length ≤ 48 * n * n ^ B := by
    calc es.length ≤ 4 * X * t := h3
      _ ≤ 4 * (12 * n) * n ^ B := by gcongr
      _ = 48 * n * n ^ B := by ring
  set T := cases X n es.length
  obtain ⟨F, hF⟩ : ∃ F : Case → Omega (draws B n) (bits n) → Prop, ∀ c χ, F c χ ↔ applies (bins n) X n P es c ∧ draws B n ≤ bits n ^ 3 * lack (bins n) X n P es (num χ) c := ⟨_, fun _ _ => Iff.rfl⟩
  have hL : 0 < bits n ^ 3 := Nat.pow_pos (bits_one n)
  -- "The displayed probability suffices": `2^h` with `h = ηQ` is at least `8^((3B+12)L)`
  have pow : 8 ^ ((3 * B + 12) * bits n) ≤ 2 ^ lost B n := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold lost
    have := Nat.mul_le_mul_left (16 * (3 * B + 20)) (Nat.pow_le_pow_right (bits_one n) (show 1 ≤ 2 by norm_num))
    rw [pow_one] at this
    refine le_trans ?_ this
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have small : ∀ c ∈ T, ((univ : Finset (Omega (draws B n) (bits n))).filter (F c)).card * 8 ^ ((3 * B + 12) * bits n) ≤ (2 ^ bits n) ^ draws B n := by
    intro c _
    by_cases hc : applies (bins n) X n P es c
    · obtain ⟨⟨g, d₀, d⟩, ⟨a, b⟩, ⟨x₁, z₂, x, j⟩⟩ := c
      obtain ⟨u, c1, c2, c3, c4⟩ := hc
      obtain ⟨r1, r2, r3⟩ := ptsAt_run (X := X) (n := n) h1 hP g u.dates.1
      have := case_count B n u.span.1 u.span.2 (evsAt X n es g d₀ d) r1 r2 u.pos u.life c1 c3 c4
      dsimp only at this r3
      rw [← r3] at this
      refine le_trans (Nat.mul_le_mul (card_le_card fun χ hχ => ?_) pow) this
      rw [mem_filter, hF] at hχ
      exact mem_filter.2 ⟨hχ.1, Nat.le_of_mul_le_mul_left ((draws_eq B n).symm.le.trans hχ.2.2) hL⟩
    · rw [filter_false_of_mem fun χ _ h => hc ((hF c χ).1 h).1, card_empty, Nat.zero_mul]
      exact Nat.zero_le _
  have un := Odds.union (univ : Finset (Omega (draws B n) (bits n))) T F small
  rw [Pr_compl]
  have sub : {χ : Omega (draws B n) (bits n) | AllDense (bins n) (bits n) X n P es (num χ)}ᶜ ⊆ {χ | ∃ c ∈ T, F c χ} := by
    intro χ hχ
    by_contra hno
    refine hχ (dense_of_cases fun h => hno ?_)
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, (hF c χ).2 h⟩
  have le2 : Pr {χ : Omega (draws B n) (bits n) | ∃ c ∈ T, F c χ} ≤ (n : ℝ) ^ (-(B : ℝ)) := by
    rw [Pr_eq]
    refine sum_small hn hX hM (two_pow_bits n) (by positivity) ?_
    exact un
  exact sub_le_sub_left ((Pr_mono sub).trans le2) 1

/-- For the cells of B2: the two conditions of `AllDense` hold in every high cell of every node, in both orientations, as long as at most `δΛ` events have come. -/
theorem cell_dense {Q M L X n : ℕ} {P : Finset Pt} {es : List Ev} {χ : Fin Q → ℕ} (h : AllDense M L X n P es χ) (hP : OneEach P) (hes : OkRun P es) (hM : 1 ≤ M)
    {N : Node} {g : Bool} {d₀ d : ℕ} (h0 : N.P₀ = ptsAt X n P es g d₀) (hNM : N.M = M) (hV : 1 ≤ N.V) (dates : d₀ ≤ d ∧ d ≤ es.length) (slab : 0 ≤ N.a ∧ N.a ≤ N.b ∧ N.b ≤ X)
    (labels : 0 ≤ N.α ∧ N.β ≤ n) {κ : ℕ × ℕ} (hκ : κ ∈ N.highs)
    (life : M * ((evsAt X n es g d₀ d).filter fun e => decide (e.InBox N.a N.b (N.rect κ).x₁ (N.rect κ).z₂)).length ≤ N.len κ) {x j : ℤ} (hx : (N.rect κ).Has x j) :
    L ^ 3 * missing M χ N.P₀ (ptsAt X n P es g d) N.a N.b (N.rect κ).x₁ (N.rect κ).z₂ x j < Q := by
  obtain ⟨r1, -, -⟩ := ptsAt_run (X := X) (n := n) hes hP g dates.1
  rw [← h0] at r1
  obtain ⟨l1, l2, l3⟩ := cell_loss r1.slotInj slab.2.1 (hNM ▸ hM) hV hκ hx
  obtain ⟨⟨a1, -⟩, -, a4⟩ := corners hκ
  have b1 := (Node.mem_starts.1 a1).1.1
  have b2 := (Node.mem_ends.1 a4).1.2
  have hxj : x ≤ j := by have := l3.1.2; have := l3.2.1; omega
  have e : ∀ x j, N.T x j = tr (ptsAt X n P es g d₀) N.a N.b x j := fun x j => by unfold Node.T; rw [h0]
  rw [hNM] at l2
  unfold Node.len at l1 l2 life
  rw [e] at l1 l2 life
  rw [e] at l2
  rw [h0]
  exact h ⟨g, d₀, d, N.a, N.b, (N.rect κ).x₁, (N.rect κ).z₂⟩ ⟨dates, slab, ⟨labels.1.trans b1, b2.trans labels.2⟩, hV.trans l1, life⟩ x j hx.1.1 hxj hx.2.2 l2

end RangeLIS.Curve.Sample
