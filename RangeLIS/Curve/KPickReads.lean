import RangeLIS.Curve.KPickMain
import RangeLIS.Curve.QHLeg

/-!
# D4, one high cell: the profiles at the adoptions

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "previous direct cut profiles", at an adoption, for both legs, with the steep extension | `Layer.Good.reads`: from `Flank.Good.score` at the last cut (`Nest.Ok.linked`) and `true_one`, `true_two` |
| the hypothesis `reads` of `HighTerm.stand` | `readsOk` |
| `HighTerm.stand` | **`standOk' : LegsOk B → StandOk B`** |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.PaperText.Below (bits)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B κ : ℕ} {I : Place} {q : Plot} {N : Num} {L : Layer A} {T : ℕ → ℕ} {D v : ℕ}

/-- **One leg at an adoption, at its exit.** -/
theorem Flank.Good.last {fan : ℕ} {F : Flank A} (h : F.Good Z W p k κ₀ B fan T D) {m : ℕ} (hm : T m ≤ D) {i x : ℤ} (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) (hx : (F.at_ i).2 ≤ x ∧ x ≤ F.J.e) :
    (F.scoreT (T m) F.J.b i x).val = F.kept W (T m) F.J.b i x ∧ (F.scoreT (T m) F.J.b i x).cost ≤ κ₀ :=
  h.score m ((h.dates.2 m).1 hm) i hi.1 hi.2 _ (linked_last (h.tree.linked i hi.1 hi.2)) x hx.1 hx.2

/-- **The profiles of both legs at an adoption** are the scores through the points of the span. -/
theorem Layer.Good.reads (hS : Site W I N q v) (hW : W.Ok B) (h : L.Good Z W p k κ₀ B κ I q T D) {m : ℕ} (hm : T m ≤ D) : L.LegsRead q.fx q.dom (T m) (row W I q (T m)) (κ₀ + 1) := by
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := hS.box
  have en : q.fx.sd.n = W.n := by rw [hS.fix]; rfl
  constructor
  · intro x r f
    have x0 : q.dom.r₁ ≤ x := f.1.1
    have r0 : 0 ≤ r := f.2.1
    have r1 : r ≤ L.lay.last := Int.lt_add_one_iff.1 f.2.2
    obtain ⟨l1, ⟨l2, l3⟩, -, l4⟩ := h.linked.one
    have e : (L.one.at_ (-r)).2 = W.n - (L.lay.pt r).2 := by rw [l4 r r0 r1, hS.fix]; rfl
    have t := h.true_one hS hW (t := T m) r0 r1 x0
    change legA L.lay (row W I q (T m)) I.a (slope q.fx) x r = _ at t
    have ab : q.fx.I.a = I.a := by rw [hS.fix]
    rw [ab, t]
    have eh : L.lay.ht r = (L.lay.pt r).2 := rfl
    simp only [Layer.readA, extA, Little.Lay.htT, eh, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    by_cases c : x ≤ (L.lay.pt r).2
    · have g := (h.legs false).1.last hm (i := -r) (x := W.n - x) ⟨l2.le.trans (neg_le_neg r1), (neg_nonpos.2 r0).trans l3.ge⟩ ⟨by show (L.one.at_ (-r)).2 ≤ _; omega, by show _ ≤ L.one.J.e; rw [l1]; show _ ≤ (q.fx.sd.n : ℤ) - q.dom.r₁; omega⟩
      rw [if_pos c, if_pos c, en]
      exact ⟨g.1, by have g2 : (L.one.scoreT (T m) L.one.J.b (-r) (W.n - x)).cost ≤ κ₀ := g.2; omega⟩
    · rw [if_neg c, if_neg c]; exact ⟨rfl, by simp⟩
  · intro r j f
    have r0 : 0 ≤ r := f.1.1
    have r1 : r ≤ L.lay.last := Int.lt_add_one_iff.1 f.1.2
    have j1 : j ≤ q.dom.c₂ := Int.lt_add_one_iff.1 f.2.2
    obtain ⟨l1, ⟨l2, l3⟩, -, l4⟩ := h.linked.two
    have t := h.true_two hS hW (t := T m) r0 r1 j1
    change legC L.lay (row W I q (T m)) I.b (slope q.fx) r j = _ at t
    have ab : q.fx.I.b = I.b := by rw [hS.fix]
    rw [ab, t]
    have eh : L.lay.ht r = (L.lay.pt r).2 := rfl
    simp only [Layer.readC, extC, Little.Lay.htT, eh, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    by_cases c : (L.lay.pt r).2 ≤ j
    · have g := (h.legs true).1.last hm (i := r) (x := j) ⟨l2.le.trans r0, r1.trans l3.ge⟩ ⟨by show (L.two.at_ r).2 ≤ _; rw [l4 r r0 r1]; exact c, by show _ ≤ L.two.J.e; rw [l1]; exact j1⟩
      rw [if_pos c, if_pos c]
      exact ⟨g.1, by have g2 : (L.two.scoreT (T m) L.two.J.b r j).cost ≤ κ₀ := g.2; omega⟩
    · rw [if_neg c, if_neg c]; exact ⟨rfl, by simp⟩

/-- **`ReadsOk` holds.** -/
theorem readsOk (B : ℕ) : ReadsOk B := by
  refine ⟨0, fun e _ => ⟨1, fun p st k κ₀ K K₁ K' A Z W I q now E L h i hi => ?_⟩⟩
  have R := h.reads E.site E.truth.1 hi
  have big : κ₀ + 1 ≤ K' := by
    refine le_trans ?_ E.big.up
    have h1 := E.big.read
    have h2 : 7 ≤ bits p.n := Logs.seven_le_bits _
    rw [pow_one, pow_one] at *
    nlinarith
  exact ⟨fun x r f => ⟨(R.first x r f).1, (R.first x r f).2.trans big⟩, fun r j f => ⟨(R.last r j f).1, (R.last r j f).2.trans big⟩⟩

/-- **`HighTerm.stand`**, from the hypothesis on the legs alone. -/
theorem standOk' (B : ℕ) (hL : LegsOk B) : StandOk B := standOk B hL (readsOk B)

end RangeLIS.Curve.Ind.Tall
