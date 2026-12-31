import RangeLIS.Curve.OCrossDefs

/-!
# The searches of a turned group in local coordinates

**Paper:** `lem:low-step`.

`Block.Good.move`: all heights `δ` lower.  `Versions.Is.back`: what the opening has found for the moved block is right for the group itself, with the family moved back.  `Block.Good.less`: a smaller bound for the differences of the weights.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Mat)

variable {σ : Type} {B : Block σ} {I : ℕ → σ → (ℤ → ℤ) → Prop} {cand : ℕ → ℤ → ℤ → ℤ → Prop} {M : Mat} {d e : ℤ} {κ t : ℕ} {r : ℕ → ℕ} {W W' : ℤ} {δ : ℤ}

/-- A moved version has the weights `w` if it has them `δ` higher. -/
def upIs (δ : ℤ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (k : ℕ) (s : σ) (w : ℤ → ℤ) : Prop := I k s fun y => w (y - δ)

theorem TermOps.Good.less {O : TermOps σ} {I : σ → (ℤ → ℤ) → Prop} {cand : ℤ → ℤ → ℤ → Prop} {r : ℕ} (h : O.Good I cand κ r W') (hW : W ≤ W') : O.Good I cand κ r W :=
  ⟨h.box, h.congr, h.start, h.bump, fun s w j i hw => h.offer s w j i fun x y a b c d => (hw x y a b c d).trans hW⟩

theorem TermOps.Good.move {O : TermOps σ} {I : σ → (ℤ → ℤ) → Prop} {cand : ℤ → ℤ → ℤ → Prop} {r : ℕ} (h : O.Good I cand κ r W) (δ : ℤ) :
    (O.move δ).Good (fun s w => I s fun y => w (y - δ)) (fun x j a => cand (x + δ) (j + δ) a) κ r W where
  box := by have := h.box; show O.x₀ - δ ≤ O.x₁ - δ ∧ O.x₀ - δ ≤ O.z₀ - δ ∧ O.z₀ - δ ≤ O.z₁ - δ; omega
  congr s w w' i e := h.congr s _ _ i fun x h1 h2 => e (x - δ) (Int.sub_le_sub_right h1 δ) (Int.sub_le_sub_right h2 δ)
  start := h.start
  bump s w x i h1 h2 := by
    have h1 : O.x₀ - δ < x := h1
    have h2 : x ≤ O.x₁ - δ := h2
    obtain ⟨a, b⟩ := h.bump s _ (x + δ) i (by omega) (by omega)
    refine ⟨?_, b⟩
    have e : (fun y => w (y - δ) + if x + δ ≤ y then (1 : ℤ) else 0) = fun y => w (y - δ) + if x ≤ y - δ then (1 : ℤ) else 0 := by
      funext y; congr 1; exact if_congr (by omega) rfl rfl
    rw [e] at a; exact a
  offer s w j i hw h1 h2 := by
    have h1 : O.z₀ - δ ≤ j := h1
    have h2 : j ≤ O.z₁ - δ := h2
    obtain ⟨a, b, c⟩ := h.offer s _ (j + δ) i (fun x y a b c d => hw (x - δ) (y - δ) (Int.sub_le_sub_right a δ) (Int.sub_le_sub_right b δ) (Int.sub_le_sub_right c δ) (Int.sub_le_sub_right d δ)) (by omega) (by omega)
    refine ⟨a, fun v hv => ?_, fun x a' x0 x1 hc => ?_⟩
    · obtain ⟨x, a', ⟨x0, x1⟩, hc, e⟩ := b v hv
      exact ⟨x - δ, a', ⟨Int.sub_le_sub_right x0 δ, Int.sub_le_sub_right x1 δ⟩, by simpa using hc, e⟩
    · have x0 : O.x₀ - δ ≤ x := x0
      have x1 : x ≤ O.x₁ - δ := x1
      obtain ⟨v, e, l⟩ := c (x + δ) a' (by omega) (by omega) hc
      exact ⟨v, e, by simpa using l⟩

theorem Block.Good.less (h : B.Good I cand M d e κ t r W') (hW : W ≤ W') : B.Good I cand M d e κ t r W :=
  ⟨fun k hk => (h.term k hk).less hW, h.inside, h.ends, h.across, h.offers, h.covered⟩

/-- **A block in local coordinates.** -/
theorem Block.Good.move (h : B.Good I cand M d e κ t r W) (δ : ℤ) {M' : Mat} {d' e' : ℤ} (hM : ∀ x j, M' x j = M (x + δ) (j + δ)) (hd : d' = d - δ) (he : e' = e - δ) :
    (B.move δ).Good (upIs δ I) (fun k x j a => cand k (x + δ) (j + δ) a) M' d' e' κ t r W := by
  subst hd he
  refine ⟨fun k hk => (h.term k hk).move δ, fun k hk => ?_, fun j h1 h2 => ?_, fun x h1 h2 => ?_, fun k hk x j a hc => ?_, fun x j h1 h2 h3 => ?_⟩
  · have := h.inside k hk
    show (d - δ ≤ (B.term k).x₀ - δ ∧ (B.term k).x₁ - δ ≤ e - δ) ∧ d - δ ≤ (B.term k).z₀ - δ ∧ (B.term k).z₁ - δ ≤ e - δ
    omega
  · obtain ⟨a, b⟩ := h.ends (j + δ) (by omega) (by omega)
    refine ⟨fun k => (a k).trans ?_, b⟩
    show _ ↔ k < B.N ∧ (B.term k).z₀ - δ ≤ j ∧ j ≤ (B.term k).z₁ - δ
    omega
  · obtain ⟨n, a, b⟩ := h.across (x + δ) (by omega) (by omega)
    refine ⟨n, fun k => (a k).trans ?_, b⟩
    show _ ↔ k < B.N ∧ (B.term k).x₀ - δ < x ∧ x ≤ (B.term k).x₁ - δ
    omega
  · obtain ⟨a, b, c⟩ := h.offers k hk _ _ _ hc
    rw [hM]
    refine ⟨?_, by omega, c⟩
    show (B.term k).z₀ - δ ≤ j ∧ j ≤ (B.term k).z₁ - δ
    omega
  · obtain ⟨k, hk, a, b⟩ := h.covered (x + δ) (j + δ) (by omega) (by omega) (by omega)
    refine ⟨k, hk, ?_, by rw [hM]; exact b⟩
    show (B.term k).x₀ - δ ≤ x ∧ x ≤ (B.term k).x₁ - δ
    omega

theorem Block.weight_move (r : ℕ → ℕ) : (B.move δ).weight r = B.weight r := rfl

/-- **The versions of the moved block are versions of the block**, for the family `δ` higher. -/
theorem Versions.Is.back {V : Versions σ} {a n₁ : ℤ} {F : Mat} (h : V.Is (B.move δ) (upIs δ I) a n₁ F κ) : V.Is B I a n₁ (fun i x => F i (x - δ)) κ := h

theorem Versions.Is.dear {V : Versions σ} {a n₁ : ℤ} {F : Mat} {κ' : ℕ} (h : V.Is B I a n₁ F κ) (hκ : κ ≤ κ') : V.Is B I a n₁ F κ' := fun i h1 h2 k hk =>
  ⟨(h i h1 h2 k hk).1.trans hκ, (h i h1 h2 k hk).2⟩

end RangeLIS.Curve.Low
