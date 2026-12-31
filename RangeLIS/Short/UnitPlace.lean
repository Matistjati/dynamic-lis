import RangeLIS.Short.LeafNear
import RangeLIS.Short.LegSeat
import RangeLIS.Short.UnitTree

/-!
# Short proof, units, part 1: a term of a unit is a term of the group

**Paper:** `sec:calculation` ("`k` events concern its object: they are in the slab and have a height in the span"), `sec:sizes`.

A unit is the same slab with fewer heights (`Sub`).  **`TermView.Good.widen`**, **`Fresh.widen`**: a term that is right for the unit is right for the group, also with larger prices.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (legFirst legSecond full feas_full)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term)

/-- The same slab, fewer heights. -/
def Sub (J I : Place) : Prop := (J.g = I.g ∧ J.a = I.a ∧ J.b = I.b) ∧ I.d ≤ J.d ∧ J.e ≤ I.e

variable {W : Truth} {I J : Place} {b u D ω κ cφ cρ ω' κ' cφ' cρ' : ℕ} {fin : Prop}

theorem Sub.pop (s : Sub J I) (D : ℕ) : J.pop W D = (spanOf I J.d J.e).pop W D := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := s
  unfold Place.pop Place.file spanOf; rw [h1, h2, h3]
theorem Sub.pts (s : Sub J I) (D : ℕ) : ptsOf W J D = ptsOf W (spanOf I J.d J.e) D := by unfold ptsOf; rw [s.pop]
theorem Sub.own (s : Sub J I) (u D : ℕ) : J.own W u D = (spanOf I J.d J.e).own W u D := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := s
  unfold Place.own spanOf; rw [h1, h2, h3]

theorem Sub.trans_ (hW : W.Ok b) (s : Sub J I) {x z : ℤ} (hx : J.d ≤ x) (hz : z ≤ J.e) : transAt W J D x z = transAt W I D x z := by
  rw [← trans_span hW s.2.1 s.2.2 hx hz]
  unfold transAt; rw [s.pts, s.1.2.1, s.1.2.2]; rfl

/-- An event in the span of a term inside the unit. -/
theorem Sub.seen_ (s : Sub J I) {x y : ℤ} (hx : J.d ≤ x) (hy : y ≤ J.e) : seen W J u D x y = seen W I u D x y := by
  have s' : Sub (spanOf I x y) J := ⟨⟨s.1.1.symm, s.1.2.1.symm, s.1.2.2.symm⟩, hx, hy⟩
  rw [seen_span hx hy, seen_span (s.2.1.trans hx) (hy.trans s.2.2)]
  congr 1
  unfold Place.own spanOf; rw [s.1.1, s.1.2.1, s.1.2.2]

variable {l : LayerView} {t : Term}

theorem Sub.fl (hW : W.Ok b) (s : Sub J I) {x p : ℤ} (hx : J.d ≤ x) (hp : (l.mk' p).2 ≤ J.e) : (l.at_ W J D).fl x p = (l.at_ W I D).fl x p := by
  show legFirst (ptsOf W J D) J.a l.mk' (Om W.n) x p = legFirst (ptsOf W I D) I.a l.mk' (Om W.n) x p
  rw [← first_span hW s.2.1 s.2.2 hx hp, s.pts, s.1.2.1]

theorem Sub.sl (hW : W.Ok b) (s : Sub J I) {p z : ℤ} (hz : z ≤ J.e) (hp : J.d ≤ (l.mk' p).2) : (l.at_ W J D).sl p z = (l.at_ W I D).sl p z := by
  show legSecond (ptsOf W J D) J.b l.mk' (Om W.n) p z = legSecond (ptsOf W I D) I.b l.mk' (Om W.n) p z
  rw [← second_span hW s.2.1 s.2.2 hz hp, s.pts, s.1.2.2]

theorem Sub.hits (hW : W.Ok b) (s : Sub J I) (inside : ∀ p, 1 ≤ p → p ≤ l.W → t.X₀ < (l.mk' p).2 ∧ (l.mk' p).2 ≤ t.C₁) (h1 : J.d ≤ t.X₀) (h2 : t.C₁ ≤ J.e) {x z : ℤ} (hx : t.Site x) (hz : t.End z) :
    (l.at_ W J D).Hits (transAt W J D) x z ↔ (l.at_ W I D).Hits (transAt W I D) x z := by
  have hx' := hx.1; have hz' := hz.2
  refine exists_congr fun p => ?_
  unfold Pass.Layer.Contact
  refine and_congr_right fun hp => ?_
  have i := inside p hp.1 hp.2
  rw [s.fl hW (h1.trans hx') (i.2.trans h2), s.sl hW (hz'.trans h2) (by omega), s.trans_ hW (h1.trans hx') (hz'.trans h2)]

theorem Sub.dense (hW : W.Ok b) (s : Sub J I) {ls : List LayerView} (inside : ∀ l ∈ ls, ∀ p, 1 ≤ p → p ≤ l.W → t.X₀ < (l.mk' p).2 ∧ (l.mk' p).2 ≤ t.C₁) (h1 : J.d ≤ t.X₀) (h2 : t.C₁ ≤ J.e) (h : Dense W J ls t D) : Dense W I ls t D := by
  classical
  intro x z hx hz
  refine le_trans (le_of_eq ?_) (h x z hx hz)
  congr 1
  refine List.countP_congr fun l hl => ?_
  rw [decide_eq_true_eq, decide_eq_true_eq, s.hits hW (inside l hl) h1 h2 hx hz]

/-- **A right term of a unit is a right term of the group.** -/
theorem TermView.Good.widen {τ : TermView} (hW : W.Ok b) (s : Sub J I) (h : τ.Good W J u D ω κ cφ cρ fin) (hω : ω ≤ ω') (hκ : κ ≤ κ') (hφ : cφ ≤ cφ') (hρ : cρ ≤ cρ') : τ.Good W I u D ω' κ' cφ' cρ' fin := by
  obtain ⟨⟨i, ic⟩, kd, o, g, th, sz⟩ := h
  have hs : seen W J u D τ.box.X₀ τ.box.C₁ = seen W I u D τ.box.X₀ τ.box.C₁ := s.seen_ i.x₀ i.c₁
  refine ⟨⟨⟨s.2.1.trans i.x₀, i.x, i.x₁.trans s.2.2, s.2.1.trans i.c₀, i.c₁.trans s.2.2⟩, ic⟩, kd, fun q e => ?_, fun ls e => ?_, fun ls e => ?_, sz⟩
  · have o := o q e
    dsimp only at o ⊢
    rw [hs] at o
    have r : ∀ E p j, (full τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁).Feas p j → transAt W I E p j = transAt W J E p j := fun E p j f => by
      have f := feas_full.1 f
      exact (s.trans_ hW (i.x₀.trans f.1.1) (f.2.2.trans i.c₁)).symm
    exact (o.congr' (r u) (r D)).larger hω hκ (Nat.mul_le_mul_right _ hφ) (Nat.mul_le_mul_right _ hρ)
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g ls e
    have ins := fun l hl => (g4 l hl).inside
    refine ⟨g1, g2, g3.trans hω, fun l hl => ?_, s.dense hW ins i.x₀ i.c₁ g5, s.dense hW ins i.x₀ i.c₁ g6⟩
    have q := g4 l hl
    rw [hs] at q
    refine ⟨by rw [← s.1.2.1, ← s.1.2.2]; exact q.marks, q.up, q.inside, ?_, ?_⟩
    · refine (q.fst.congr' (fun p j f => ?_) (fun p j f => ?_)).larger hω hκ (Nat.mul_le_mul_right _ hφ) (Nat.mul_le_mul_right _ hρ) <;>
        · have f := feas_full.1 f
          exact (s.fl hW (i.x₀.trans f.1.1) ((q.inside j f.2.1 f.2.2).2.trans i.c₁)).symm
    · refine (q.snd.congr' (fun p j f => ?_) (fun p j f => ?_)).larger hω hκ (Nat.mul_le_mul_right _ hφ) (Nat.mul_le_mul_right _ hρ) <;>
        · have f := feas_full.1 f
          exact (s.sl hW (f.2.2.trans i.c₁) (i.x₀.trans (q.inside p f.1.1 f.1.2).1.le)).symm
  · obtain ⟨Λ, ⟨a, a'⟩, c⟩ := th ls e
    refine ⟨Λ, ⟨?_, ?_⟩, fun l hl => (c l hl).trans (Nat.mul_le_mul_right _ hω)⟩
    · rw [← s.trans_ hW i.x₀ i.c₁]; exact a
    · rw [← s.trans_ hW i.x₀ i.c₁]; exact a'

theorem Fresh.widen {τ : TermView} (s : Sub J I) (h : Fresh W J u τ) (box : τ.box.In J.d J.e) (kd : τ.box.X₁ ≤ τ.box.C₁) : Fresh W I u τ := by
  have mem : ∀ c, c ∈ J.pop W u ↔ c ∈ I.pop W u ∧ J.d < c.2 ∧ c.2 ≤ J.e := fun c => by rw [s.pop]; exact mem_span s.2.1 s.2.2
  refine ⟨⟨h.rows.1, fun x => (h.rows.2 x).trans (and_congr_right fun hx => ?_)⟩, le_trans (le_of_eq ?_) h.points⟩
  · by_cases e : x = τ.box.X₁
    · simp [e]
    · rw [or_iff_right e, or_iff_right e]
      refine exists_congr fun c => ⟨fun q => ⟨((mem c).1 q.1).1, q.2⟩, fun q => ⟨(mem c).2 ⟨q.1, ?_⟩, q.2⟩⟩
      have a := hx.1; have a' := hx.2; have b := box.x₀; have b' := box.c₁
      rw [q.2]; omega
  · congr 1
    ext c
    rw [Finset.mem_filter, Finset.mem_filter, mem]
    have b := box.x₀; have b' := box.c₁
    exact ⟨fun q => ⟨⟨q.1, by omega, by omega⟩, q.2⟩, fun q => ⟨q.1.1, q.2⟩⟩

end RangeLIS.Short
