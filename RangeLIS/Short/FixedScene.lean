import RangeLIS.Short.FixedCut
import RangeLIS.Short.FixedDefs
import RangeLIS.Short.BottomFacts
import RangeLIS.Short.LeafSide
import RangeLIS.Curve.LTextStatic

/-!
# lem:fixed, part 5: scores of the two kinds

**Paper:** `lem:fixed`: "either the transfer of the slab on this range, or the extended legs from `p ≤ S` sources"; "The old scores are read by lem:static-index".

| here | |
|---|---|
| `Right leg W G` | what the parent gives |
| `matOf leg W G D` | the scores at the date `D`, by (name, height); names `r₀Of … r₁Of` |
| `cutOf leg W G D c` | the same at the slot `c` |
| **`scene_ok`** | `sceneT`: the time, the reads at all slots, the rectangles |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open WaveLIS (score)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le unit_le lg_le_L)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Short.Bottom (pts_fit steep_gap Srcs)

variable {b : ℕ} {W : Truth} {leg : Bool} {G : Given} {D : ℕ}

/-- What the parent gives. -/
structure Right (leg : Bool) (W : Truth) (G : Given) : Prop where
  place : G.I.Ok W
  seed : G.sd = W.seed
  srcs : Srcs G.I G.src
  some : leg = true → G.src ≠ []

def r₀Of (leg : Bool) (G : Given) : ℤ := if leg then G.i₀ else G.I.d
def r₁Of (leg : Bool) (G : Given) : ℤ := if leg then G.i₀ + G.src.length - 1 else G.I.e
def shapeOf (leg : Bool) (G : Given) : Shape := full (r₀Of leg G) (r₁Of leg G) G.I.d G.I.e

/-- The scores at the slot `c`. -/
noncomputable def cutOf (leg : Bool) (W : Truth) (G : Given) (D : ℕ) (c : ℤ) : Mat :=
  if leg then legSecond (ptsOf W G.I D) c (source' G.src G.i₀) (Om W.n) else transfer (ptsOf W G.I D) G.I.a c (Om W.n)
noncomputable def matOf (leg : Bool) (W : Truth) (G : Given) (D : ℕ) : Mat := cutOf leg W G D G.I.b

theorem matOf_leg : matOf true W G D = legsAt W G.I G.src G.i₀ D := rfl
theorem matOf_trans : matOf false W G D = transAt W G.I D := rfl

/-- The name `i` has a profile at the slot `c`. -/
def Has (leg : Bool) (G : Given) (c i : ℤ) : Prop := leg = true → (source' G.src G.i₀ i).1 ≤ c

theorem Right.long (h : Right leg W G) (hW : W.Ok b) : G.I.b - G.I.a ≤ ((12 * W.n : ℕ) : ℤ) ∧ G.I.e - G.I.d ≤ ((12 * W.n : ℕ) : ℤ) := by
  have h1 := h.place.slab; have h2 := h.place.labels; have h3 := hW.pos.2
  constructor <;> push_cast <;> omega

/-- The numbers of `lem:signed` for the names and heights. -/
theorem Right.sizes (h : Right leg W G) : Curve.Text.Sizes (12 * W.n + 1) (r₀Of leg G) (r₁Of leg G) G.I.d G.I.e := by
  have h1 := LegRects.src_few h.srcs.fit h.place.labels.2.1
  have h2 := h.place.labels
  cases leg with
  | true =>
    have := List.length_pos_iff.2 (h.some rfl)
    change Curve.Text.Sizes _ G.i₀ (G.i₀ + G.src.length - 1) _ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> omega
  | false =>
    change Curve.Text.Sizes _ G.I.d G.I.e _ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> omega

/-- "at most `n` points": their heights are different. -/
theorem pts_le (hW : W.Ok b) (hI : G.I.Ok W) (D : ℕ) : (ptsOf W G.I D).length ≤ W.n := by
  have h := Clock.pts_few (J := G.I) (D := D) hW hI.labels.2.1
  have := hI.labels; omega

/-- **lem:static-index (a), (b), at all slots.** -/
theorem scene_ok : ∃ a, ∀ {b : ℕ} {W : Truth} {leg : Bool} {G : Given} (D : ℕ), W.Ok b → Right leg W G → let r := sceneT leg G (ptsOf W G.I D)
    r.cost ≤ L W.n ^ a * (1 + (ptsOf W G.I D).length + G.src.length) ∧
      (∀ c i z, G.I.a ≤ c → c ≤ G.I.b → (shapeOf leg G).Feas i z → Has leg G c i → (r.val.1 c i z).val = cutOf leg W G D c i z ∧ (r.val.1 c i z).cost ≤ L W.n ^ a) ∧
      (r.val.2.length ≤ 2 * (ptsOf W G.I D).length + 1 ∧ (∀ x ∈ r.val.2, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂)) ∧
      ∀ D', ∀ i z, (shapeOf leg G).Feas i z → matOf leg W G D' i z - matOf leg W G D i z = rectSum (sceneT leg G (ptsOf W G.I D')).val.2 i z - rectSum r.val.2 i z := by
  obtain ⟨β₁, h₁⟩ := LegRects.lem_static_index_b
  obtain ⟨β₂, h₂⟩ := scores_cut
  obtain ⟨β₃, h₃⟩ := Curve.Text.lem_static_index_a
  obtain ⟨P, h₄⟩ := staticGood
  obtain ⟨P', h₅⟩ := triangleGood
  obtain ⟨β₄, k₄⟩ := LegRects.unit_square P
  refine ⟨2 * (β₁ + β₂ + β₃ + β₄) + 1, fun {b W leg G} D hW h => ?_⟩
  have six := six_le W.n
  have ab := h.place.slab.2.1
  have de := h.place.labels.2.1
  obtain ⟨l1, l2⟩ := h.long hW
  have big : ∀ β, β ≤ β₁ + β₂ + β₃ + β₄ → 2 * L (12 * W.n) ^ β ≤ L W.n ^ (2 * (β₁ + β₂ + β₃ + β₄) + 1) := fun β hβ => by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul ((L_twelve W.n β).trans (pow_mono _ (by omega))) (by omega)
  have one : ∀ β, 1 ≤ L (12 * W.n) ^ β := fun β => L_one _ _
  have seed : G.sd.n = W.n := by rw [h.seed]; rfl
  cases leg with
  | true =>
    have S := fun D => h₁ (12 * W.n) (ptsOf W G.I D) G.src G.I.a G.I.b G.I.d G.I.e G.i₀ (pts_fit hW G.I D) h.srcs.fit ab de l1 l2
    obtain ⟨c1, -, c3, c4, c5⟩ := S D
    obtain ⟨-, d2⟩ := h₂ (12 * W.n) (ptsOf W G.I D) G.src G.I.a G.I.b G.I.d G.I.e (pts_fit hW G.I D) h.srcs.fit ab de l1 l2
    refine ⟨?_, fun c i z ha hb f hv => ?_, ⟨?_, fun x hx => ?_⟩, fun D' i z f => ?_⟩
    · have e : (sceneT true G (ptsOf W G.I D)).cost = (LegRects.legRectsT (ptsOf W G.I D) G.src G.I.a G.I.b G.I.d G.I.e G.i₀).cost + (G.src.length + 1) := by
        simp [sceneT]
      rw [e]
      have k1 := Nat.mul_le_mul_right (1 + (ptsOf W G.I D).length + G.src.length) (big β₁ (by omega))
      have k2 := Nat.mul_le_mul_right (1 + (ptsOf W G.I D).length + G.src.length) (one β₁)
      rw [Nat.mul_assoc] at k1
      omega
    · have f' := feas_full.1 f
      simp only [r₀Of, r₁Of, if_true] at f'
      have hv := hv rfl
      have e : (sceneT true G (ptsOf W G.I D)).val.1 c i z = (do
          tick
          if (source' G.src G.i₀ i).2 ≤ z then LegRects.legRead (LegRects.scoresT (ptsOf W G.I D) G.src G.I.a G.I.b G.I.d G.I.e).val G.src.length G.I.a c G.I.d G.i₀ i z else return -Om W.n * ((source' G.src G.i₀ i).2 - z)) := by
        simp only [sceneT, if_true, val_bind, val_toArrayL, val_pure, seed, source', LegRects.legRectsT]
        simp
      rw [e]
      unfold cutOf legSecond
      rw [if_pos rfl]
      by_cases q : (source' G.src G.i₀ i).2 ≤ z
      · obtain ⟨r1, r2⟩ := d2 G.i₀ i c z f'.1.1 f'.1.2 hv hb q f'.2.2
        simp only [val_bind, cost_bind, val_tick, cost_tick, if_pos q]
        exact ⟨r1, by have := big β₂ (by omega); have := one β₂; omega⟩
      · simp only [val_bind, cost_bind, val_tick, cost_tick, if_neg q, val_pure, cost_pure]
        exact ⟨trivial, by have := big β₂ (by omega); have := one β₂; omega⟩
    · have : (sceneT true G (ptsOf W G.I D)).val.2 = (LegRects.legRectsT (ptsOf W G.I D) G.src G.I.a G.I.b G.I.d G.I.e G.i₀).val.2 := rfl
      rw [this]; omega
    · have := c4 x hx; exact ⟨this.1.2.1, this.2.1.2.1⟩
    · have f' := feas_full.1 f
      simp only [r₀Of, r₁Of, if_true] at f'
      rw [matOf_leg, matOf_leg, steep_gap]
      have e1 := (S D').2.2.2.2 i z f'.1.1 f'.1.2 f'.2.2
      have e2 := c5 i z f'.1.1 f'.1.2 f'.2.2
      rw [← e1, ← e2]; rfl
  | false =>
    have few : ∀ D, (ptsOf W G.I D).length ≤ 12 * W.n := fun D => (pts_le hW h.place D).trans (by omega)
    have S := fun D => h₃ (12 * W.n) (ptsOf W G.I D) G.I.a G.I.b G.I.d G.I.e (pts_fit hW G.I D) ab de l2 (few D)
    obtain ⟨c1, -, c3, c4, c5⟩ := S D
    obtain ⟨-, d2⟩ := h₄ (12 * W.n) (ptsOf W G.I D) G.I.a G.I.b G.I.d G.I.e (pts_fit hW G.I D) (few D)
    obtain ⟨d3, -⟩ := h₅ (12 * W.n) (ptsOf W G.I D) G.I.a G.I.b G.I.d G.I.e (pts_fit hW G.I D) ab de l2 (few D)
    refine ⟨?_, fun c i z ha hb f _ => ?_, ⟨c3, c4⟩, fun D' i z f => ?_⟩
    · have e : (sceneT false G (ptsOf W G.I D)).cost = (triangleT (ptsOf W G.I D) G.I.b G.I.d G.I.e).cost := by simp [sceneT]
      rw [e]
      have k1 := big β₃ (by omega)
      exact c1.trans (Nat.mul_le_mul (by omega) (by omega))
    · have e : (sceneT false G (ptsOf W G.I D)).val.1 c i z = (do
          tick
          if i ≤ z then (transferT (ptsOf W G.I D)).val.readT i c z else return -Om W.n * (i - z)) := by
        simp only [sceneT, Bool.false_eq_true, if_false, val_bind, val_pure, seed, d3]
      rw [e]
      unfold cutOf transfer
      simp only [Bool.false_eq_true, if_false]
      have u := k₄ (12 * W.n) (12 * W.n) (by nlinarith)
      have k1 := big β₄ (by omega)
      have k2 := one β₄
      by_cases q : i ≤ z
      · obtain ⟨r1, r2⟩ := d2 i c z q ha
        simp only [val_bind, cost_bind, val_tick, cost_tick, if_pos q]
        exact ⟨r1, by omega⟩
      · simp only [val_bind, cost_bind, val_tick, cost_tick, if_neg q, val_pure, cost_pure]
        exact ⟨trivial, by omega⟩
    · have e1 := (S D').2.2.2.2 i z f
      have e2 := c5 i z f
      have t : ∀ D, (sceneT false G (ptsOf W G.I D)).val.2 = (triangleT (ptsOf W G.I D) G.I.b G.I.d G.I.e).val.2 := fun _ => rfl
      rw [t, t, e1, e2, matOf_trans, matOf_trans]
      unfold transAt transfer Curve.trans
      split_ifs <;> ring

end RangeLIS.Short.Fixed
