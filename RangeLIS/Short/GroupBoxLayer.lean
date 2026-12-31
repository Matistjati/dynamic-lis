import RangeLIS.Short.GroupBoxOld
import RangeLIS.Short.GroupBoxPlace

/-!
# Short proof: lem:group-boxes, one layer

`LayBox`: a box in the words of one layer: the corners now are solved, both contacts are first contacts.  `finT_spec`: the job is right (`Job.Good`), and what the layer returns is `Job.ret`.  `layB_spec`: all boxes in one layer; the helpers' flags are the jobs without answer.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box Ordered full)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass
open OldRow (Old)

section
variable {τ : Type} {K : LayDesk τ} {t : Term} {Go G : Group} {nT : ℕ} {lo l : Layer} {κ φ ρ : ℕ}

/-- The corners of a box are solved now, and `ΔF` is constant on the hull. -/
def PreOk (Go G : Group) (t : Term) (p : Pre) : Prop := Setup Go G t p.q.B p.q.fst.x p.q.lst.x p.q.ξ₁ ∧ p.q.fst.v = G.val p.q.B.r₁ p.q.B.c₁ ∧ p.q.lst.v = G.val p.q.B.r₂ p.q.B.c₂

theorem at_read {E : Old τ} {r0 r1 c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) {i z s : ℤ} (hi : i0 ≤ i ∧ i ≤ i1) (hz : c0 ≤ z ∧ z ≤ c1) (hs : r0 ≤ s ∧ s ≤ r1) :
    (E.at i z s).val = F i s + S s z ∧ (E.at i z s).cost ≤ 2 * κ := by
  obtain ⟨e1, e2⟩ := h.F i s hi.1 hi.2 hs.1 hs.2
  obtain ⟨f1, f2⟩ := h.S s z hs.1 hs.2 hz.1 hz.2
  simp only [Old.at, val_bind, cost_bind, val_pure, cost_pure]
  exact ⟨by rw [e1, f1], by omega⟩

/-- **One box in one layer.** -/
theorem finT_spec {a₀ b₀ : ℤ} {nF : ℕ} (S : LaySit K t a₀ b₀ nF nT Go.F G.F Go.T G.T lo l κ φ ρ) {e : Pre × ℤ × ℤ} (h : PreOk Go G t e.1) (hab : a₀ ≤ e.1.q.B.r₁ ∧ e.1.q.B.r₂ ≤ b₀) (r₁ : l.First G.T e.1.q.fst.x e.1.q.B.c₁ e.2.1)
    (r₂ : l.First G.T e.1.q.lst.x e.1.q.B.c₂ e.2.2) {a c : Option ℤ}
    (ha : ∀ v ∈ a, ∀ x p, (e.1.q.fst.x ≤ x ∧ x ≤ e.1.q.lst.x) → (e.2.1 ≤ p ∧ p ≤ e.2.2) → l.fl x p - lo.fl x p = v) (hc : ∀ v ∈ c, ∀ p z, (e.2.1 ≤ p ∧ p ≤ e.2.2) → (e.1.q.B.c₁ ≤ z ∧ z ≤ e.1.q.B.c₂) → l.sl p z - lo.sl p z = v) :
    let r := finT K (e, a, c)
    r.val.1.Good t Go.F G.T lo l e.1.q.B e.1.q.fst.x e.1.q.lst.x ∧ (r.val.1.ansA = a ∧ r.val.1.ansC = c) ∧ r.val.2 = r.val.1.ret t Go.F G.F lo l e.1.q.B e.1.q.fst.x e.1.q.lst.x e.1.q.ξ₁ ∧ r.cost ≤ 12 * κ := by
  obtain ⟨⟨q, v₁, o₁, v₂, o₂⟩, p₁, p₂⟩ := e
  dsimp only at h hab r₁ r₂ ha hc ⊢
  obtain ⟨U, hv₁, hv₂⟩ := h
  dsimp only at U hv₁ hv₂
  have W1 : 1 ≤ l.W := r₁.1.1.1.trans r₁.1.1.2
  obtain ⟨I, d1⟩ := S.site W1
  obtain ⟨I', d2⟩ := S.pivot W1
  have n1 : a₀ ≤ q.B.r₁ ∧ q.B.r₁ ≤ b₀ := ⟨hab.1, U.ne.1.trans hab.2⟩
  have n2 : a₀ ≤ q.B.r₂ ∧ q.B.r₂ ≤ b₀ := ⟨hab.1.trans U.ne.1, hab.2⟩
  have e1 : t.C₀ ≤ q.B.c₁ ∧ q.B.c₁ ≤ t.C₁ := ⟨U.ends.1, U.ne.2.trans U.ends.2⟩
  have e2 : t.C₀ ≤ q.B.c₂ ∧ q.B.c₂ ≤ t.C₁ := ⟨U.ends.1.trans U.ne.2, U.ends.2⟩
  obtain ⟨a1, a2, a3⟩ := askOld_spec d1 U.term.x n1 r₁.1.1
  obtain ⟨b1, b2, b3⟩ := askOld_spec d1 U.term.x n2 r₂.1.1
  obtain ⟨g1, g2, g3⟩ := askOld_spec d2 W1 n1 e1
  obtain ⟨h1, h2, h3⟩ := askOld_spec d2 W1 n2 e2
  obtain ⟨w1, w2⟩ := at_read d1 n1 r₁.1.1 U.inX.1
  obtain ⟨x1, x2⟩ := at_read d1 n2 r₂.1.1 U.inX.2
  have J : (⟨p₁, p₂, (askOld K.site q.B.r₁ p₁).val.2, (askOld K.site q.B.r₂ p₂).val.2, (askOld K.pivot q.B.r₁ q.B.c₁).val.2, (askOld K.pivot q.B.r₂ q.B.c₂).val.2, a, c⟩ : Job).Good t Go.F G.T lo l q.B q.fst.x q.lst.x :=
    ⟨r₁, r₂, a1, b1, by rw [S.W.1]; exact g1, by rw [S.W.1]; exact h1, ha, hc⟩
  obtain ⟨-, -, c1, c2, -, -⟩ := J.corners U S.okN
  have v1 := (hit_term U.term S.okN U.ok'.famF ⟨U.names.1, U.ne.1.trans U.names.2⟩ e1 (U.site₁.sub U.term.x₀ U.term.x₁ U.inX.1.1 U.inX.1.2) r₁).1.trans (bar_val U.term U.site₁ U.inX.1)
  have v2 := (hit_term U.term S.okN U.ok'.famF ⟨U.names.1.trans U.ne.1, U.names.2⟩ e2 (U.site₂.sub U.term.x₀ U.term.x₁ U.inX.2.1 U.inX.2.2) r₂).1.trans (bar_val U.term U.site₂ U.inX.2)
  have xx : q.fst.x ≤ q.lst.x := lbest_mono U.ok'.famF U.ok'.ordT U.names.1 U.ne.1 U.names.2 (U.term.c₀.trans e1.1) U.ne.2 (e2.2.trans U.term.c₁) U.site₁ U.site₂
  have pp := (J.corners U S.okN).1
  have k1 := U.const q.B.r₁ q.fst.x ⟨le_rfl, U.ne.1⟩ ⟨le_rfl, xx⟩
  have k2 := U.const q.B.r₂ q.lst.x ⟨U.ne.1, le_rfl⟩ ⟨xx, le_rfl⟩
  refine ⟨J, ⟨rfl, rfl⟩, ?_, ?_⟩
  · unfold Job.ret Job.sndItem finT
    simp only [val_bind, val_pure]
    have o1 : lo.g t.X₀ t.X₁ Go.F q.B.r₁ q.B.c₁ = (askOld K.pivot q.B.r₁ q.B.c₁).val.1 := by rw [g2]; unfold Layer.g; rw [S.W.1]
    have o2 : lo.g t.X₀ t.X₁ Go.F q.B.r₂ q.B.c₂ = (askOld K.pivot q.B.r₂ q.B.c₂).val.1 := by rw [h2]; unfold Layer.g; rw [S.W.1]
    rw [v1, v2, o1, o2, hv₁, hv₂]
    congr 2
    cases a with
    | none => rfl
    | some α =>
      have A1 := ha α rfl q.fst.x p₁ ⟨le_rfl, xx⟩ ⟨le_rfl, pp⟩
      have A2 := ha α rfl q.lst.x p₂ ⟨xx, le_rfl⟩ ⟨pp, le_rfl⟩
      have m1 : l.w t.X₀ t.X₁ G.F q.B.r₁ p₁ = G.F q.B.r₁ q.fst.x + l.fl q.fst.x p₁ := c1.mx
      have m2 : l.w t.X₀ t.X₁ G.F q.B.r₂ p₂ = G.F q.B.r₂ q.lst.x + l.fl q.lst.x p₂ := c2.mx
      have m3 : lo.w t.X₀ t.X₁ Go.F q.B.r₁ p₁ = (askOld K.site q.B.r₁ p₁).val.1 := a2.symm
      have m4 : lo.w t.X₀ t.X₁ Go.F q.B.r₂ p₂ = (askOld K.site q.B.r₂ p₂).val.1 := b2.symm
      unfold Job.fstItem
      rw [m1, m2, m3, m4, w1, x1]
      simp only [Option.getD_some]
      congr 2 <;> omega
  · unfold finT
    simp only [cost_bind, cost_pure]
    omega

end

end RangeLIS.Short.Grp
