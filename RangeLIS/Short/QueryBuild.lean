import RangeLIS.Short.QueryLayer
import RangeLIS.Short.SweepBlock

/-!
# lem:query: the legs of a layer at a date, and the build of the selectors

**Paper:** `lem:query`, "Cost of the selectors": "By the proof of lem:pick two selectors are built in `≲ 1 + W + Λ` time … Since `W > ℓ_*`, eq:pivots gives `Λ ≤ M m_*/W`".

* `Piv`: what is said of the pivots alone.  `scores_ok`: the legs satisfy the hypotheses of lem:pick; `offer_ok`: lem:steep (b) for a layer.
* **`lays_ok`**: all selectors of a term, `≤ (U + 1) 6 ω² (size + points/ℓ)`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Sel (Marks)
open WaveLIS (score)
open RangeLIS.Curve (legFirst legSecond full feas_full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Rates (Geo Scores Built Room selBuild)

variable {b : ℕ} {W : Truth} {I : Place} {t : Term} {l l' : LayerView}

/-- The pivots of a layer of the term `t`. -/
structure Piv (I : Place) (t : Term) (l : LayerView) : Prop where
  marks : Marks I.a I.b 1 l.W l.mk'
  up : ∀ p q, 1 ≤ p → p < q → q ≤ l.W → ht l p < ht l q
  inside : ∀ p, 1 ≤ p → p ≤ l.W → t.X₀ < ht l p ∧ ht l p ≤ t.C₁

theorem LayerView.Good.piv {u D ω κ cφ cρ k : ℕ} {fin : Prop} (g : l.Good W I u D ω κ cφ cρ fin t k) : Piv I t l := ⟨g.marks, g.up, g.inside⟩

theorem mk_eq (h : l'.ps = l.ps) : l'.mk' = l.mk' := by funext p; unfold LayerView.mk'; rw [h]
theorem W_eq (h : l'.ps = l.ps) : l'.W = l.W := by unfold LayerView.W; rw [h]
theorem ht_eq (h : l'.ps = l.ps) : ht l' = ht l := by funext p; unfold ht; rw [mk_eq h]
theorem at_eq (h : l'.ps = l.ps) (D : ℕ) : l'.at_ W I D = l.at_ W I D := by unfold LayerView.at_; rw [mk_eq h, W_eq h]

theorem Piv.cast (g : Piv I t l) (h : l'.ps = l.ps) : Piv I t l' :=
  ⟨by rw [mk_eq h, W_eq h]; exact g.marks, by rw [ht_eq h, W_eq h]; exact g.up, by rw [ht_eq h, W_eq h]; exact g.inside⟩

/-- Pivots have different heights. -/
theorem Piv.high (g : Piv I t l) : ∀ k : ℕ, (k : ℤ) + 1 ≤ l.W → t.X₀ + (k + 1) ≤ ht l (k + 1)
  | 0, h => by have := (g.inside 1 le_rfl (by simpa using h)).1; simp only [Nat.cast_zero, zero_add]; omega
  | k + 1, h => by
    push_cast at h ⊢
    have a := Piv.high g k (by omega)
    have := g.up (k + 1) (k + 1 + 1) (by omega) (by omega) h
    omega

theorem Piv.few (g : Piv I t l) (h : t.X₀ ≤ t.C₁) : l.W ≤ t.C₁ - t.X₀ := by
  have w : 0 ≤ l.W := Int.natCast_nonneg _
  rcases eq_or_lt_of_le w with e | e
  · omega
  · have a := g.high (l.W - 1).toNat (by omega)
    have b := (g.inside l.W (by omega) le_rfl).2
    have : (((l.W - 1).toNat : ℕ) : ℤ) + 1 = l.W := by omega
    rw [this] at a; omega

section legs
variable (hW : W.Ok b) (hI : I.Ok W) (g : Piv I t l) (box : t.In I.d I.e ∧ t.C₀ ≤ t.C₁) (sep : t.X₁ < t.C₀)
include g box sep

theorem geo_ok : (geoOf t l.W).Ok (ht l) := ⟨⟨box.1.x, sep⟩, ⟨le_rfl, box.2⟩, g.up⟩

include hI in
theorem room_ok : Room (geoOf t l.W) W.n := by
  have := hI.labels
  have := box.1.x₀; have := box.1.x; have := box.1.x₁; have := box.1.c₀; have := box.1.c₁
  have := g.few (by omega)
  exact ⟨by simp only [geoOf]; omega, by simp only [geoOf]; omega, by simp only [geoOf]; omega⟩

omit g box sep in
theorem score_wide {Z : List (ℤ × ℤ)} {u v u' v' : ℤ × ℤ} (h : u'.1 ≤ u.1 ∧ u'.2 ≤ u.2) (h' : v.1 ≤ v'.1 ∧ v.2 ≤ v'.2) : score Z u v ≤ score Z u' v' := by
  unfold score
  refine Nat.cast_le.2 (DynLIS.lis_mono (List.Sublist.map _ (List.monotone_filter_right _ fun c hc => ?_)))
  simp only [WaveLIS.interior, decide_eq_true_eq] at hc ⊢
  omega

include hW hI in
/-- **The legs at the date `D`**, if the whole rectangle has at most the score `Λ`. -/
theorem scores_ok {D Λ : ℕ} (hΛ : transAt W I D t.X₀ t.C₁ ≤ Λ) : Scores (geoOf t l.W) (ht l) (l.at_ W I D).fl (l.at_ W I D).sl Λ := by
  obtain ⟨p1, p2⟩ := pts_ok (I := I) (u := D) hW
  have Ω1 : 1 ≤ Om W.n := by have := (Om_big W.n).2; omega
  have mono : ∀ {j k}, 1 ≤ j → j ≤ k → k ≤ l.W → ht l j ≤ ht l k := fun {j k} h1 h2 h3 => by
    rcases eq_or_lt_of_le h2 with rfl | h
    · exact le_rfl
    · exact (g.up j k h1 h h3).le
  have whole : transAt W I D t.X₀ t.C₁ = score (ptsOf W I D) (I.a, t.X₀) (I.b, t.C₁) := if_pos (by have := box.1.x; omega)
  rw [whole] at hΛ
  have eA : ∀ x p, x ≤ ht l p → (l.at_ W I D).fl x p = score (ptsOf W I D) (I.a, x) (l.mk' p) := fun x p h => if_pos h
  have eC : ∀ p j, ht l p ≤ j → (l.at_ W I D).sl p j = score (ptsOf W I D) (l.mk' p) (I.b, j) := fun p j h => if_pos h
  refine ⟨fun i s j k h1 h2 a b => ?_, fun i s j k h1 h2 a b => ?_, fun x p h => ?_, fun p j h => ?_⟩
  · refine ⟨⟨⟨a.1, b.2.1, h1.trans b.2.2⟩, ⟨b.1, a.2.1, b.2.2.trans (mono b.2.1.1 h2 a.2.1.2)⟩⟩, ?_⟩
    exact Curve.first_rising p1 p2 g.marks Ω1 t.X₀ t.X₁ i s j k (feas_full.2 ⟨a.1, b.2.1⟩).1 h1 (feas_full.2 ⟨b.1, b.2.1⟩) h2 (by have := a.2.1.2; show k < l.W + 1; simp only [geoOf] at this; omega)
  · refine ⟨⟨⟨a.1, b.2.1, (mono a.1.1 h1 b.1.2).trans b.2.2⟩, ⟨b.1, a.2.1, b.2.2.trans h2⟩⟩, ?_⟩
    exact Curve.second_rising p1 p2 g.marks Ω1 t.C₀ t.C₁ i s j k (feas_full.2 ⟨a.1, b.2.1⟩).1 h1 (feas_full.2 ⟨b.1, b.2.1⟩) h2 (by have := a.2.1.2; show k < t.C₁ + 1; simp only [geoOf] at this; omega)
  · rw [eA x p h.2.2]
    have m1 := (g.marks.col p h.2.1.1 h.2.1.2).2
    have m2 := (g.inside p h.2.1.1 h.2.1.2).2
    have m := score_wide (Z := ptsOf W I D) (u := (I.a, x)) (v := l.mk' p) (u' := (I.a, t.X₀)) (v' := (I.b, t.C₁)) ⟨le_rfl, h.1.1⟩ ⟨m1, m2⟩
    exact ⟨Curve.score_pos _ _ _, m.trans hΛ⟩
  · rw [eC p j h.2.2]
    have m1 := (g.marks.col p h.1.1 h.1.2).1
    have m2 := (g.inside p h.1.1 h.1.2).1.le
    have m := score_wide (Z := ptsOf W I D) (u := l.mk' p) (v := (I.b, j)) (u' := (I.a, t.X₀)) (v' := (I.b, t.C₁)) ⟨m1, m2⟩ ⟨le_rfl, h.2.1.2⟩
    exact ⟨Curve.score_pos _ _ _, m.trans hΛ⟩

include hW hI in
/-- "`A(x,p) + C(p,z) ≤ T(x,z)` … and equality is possible only if `x ≤ p₂ ≤ z`." -/
theorem offer_ok (D : ℕ) {x z p : ℤ} (hx : t.X₀ ≤ x ∧ x ≤ t.X₁) (hz : t.C₀ ≤ z ∧ z ≤ t.C₁) (hp : 1 ≤ p ∧ p ≤ l.W) :
    (l.at_ W I D).fl x p + (l.at_ W I D).sl p z ≤ transAt W I D x z ∧ ((l.at_ W I D).fl x p + (l.at_ W I D).sl p z = transAt W I D x z → Fit l x z p) := by
  obtain ⟨p1, p2⟩ := pts_ok (I := I) (u := D) hW
  have := hI.labels
  have := (Om_big W.n).1
  have := box.1.x₀; have := box.1.c₁
  have i := g.inside p hp.1 hp.2
  obtain ⟨o1, o2⟩ := steep_b (Ω := Om W.n) (h₀ := I.d) (h₁ := I.e) (x := x) (z := z) (p := p) (mk := l.mk') p1 p2 (by omega) (g.marks.col p hp.1 hp.2) ⟨by unfold ht at i; omega, by unfold ht at i; omega⟩ (by omega) (by omega) (by omega)
  exact ⟨o1, fun e => ⟨hp, o2 e⟩⟩

end legs

/-- The price of one selector. -/
def selU (n ω : ℕ) : ℕ := selBuild.1.unit n ω

/-- **The selectors of a term**, for the legs at the date `u`; `q` stands for `points/ℓ`. -/
theorem lays_ok (hW : W.Ok b) (hI : I.Ok W) (box : t.In I.d I.e ∧ t.C₀ ≤ t.C₁) (sep : t.X₁ < t.C₀) {u ω ℓ Λ pts : ℕ} (hω : 1 ≤ ω) (hℓ : 1 ≤ ℓ) (hΛ : transAt W I u t.X₀ t.C₁ ≤ Λ) :
    ∀ ls : List LayerView, (∀ l ∈ ls, Piv I t l ∧ l.ps.size * Λ ≤ ω * pts ∧ Curve.Entry.Reads l.fst.old (full t.X₀ t.X₁ 1 l.W) (l.at_ W I u).fl ω ∧ Curve.Entry.Reads l.snd.old (full 1 l.W t.C₀ t.C₁) (l.at_ W I u).sl ω) →
      List.Forall₂ (fun l b => b.1 = l ∧ (ℓ < l.ps.size → Built (geoOf t l.W) (ht l) (l.at_ W I u).fl (l.at_ W I u).sl W.n b.2.m b.2.low b.2.up)) ls (laysT ℓ t ls).val ∧
        (laysT ℓ t ls).cost ≤ (selU W.n ω + 1) * (ls.length * (ω * (pts / ℓ) + ω + 2) + (ls.map fun l => l.ps.size).sum) + 1
  | [], _ => ⟨.nil, by simp [laysT]⟩
  | l :: ls, h => by
    obtain ⟨i1, i2⟩ := lays_ok hW hI box sep hω hℓ hΛ ls fun l' hl => h l' (List.mem_cons_of_mem _ hl)
    obtain ⟨g, th, rA, rC⟩ := h l List.mem_cons_self
    have reads : (legsOf l).Reads (geoOf t l.W) (ht l) (l.at_ W I u).fl (l.at_ W I u).sl ω :=
      ⟨fun p _ _ => ⟨rfl, hω⟩, fun x' p h => rA x' p (feas_full.2 ⟨h.1, h.2.1⟩), fun p j h => rC p j (feas_full.2 ⟨h.1, h.2.1⟩)⟩
    obtain ⟨s1, s2⟩ := selBuild.2 W.n ω ℓ Λ (geoOf t l.W) (ht l) _ _ (legsOf l) (geo_ok g box sep) (scores_ok hW hI g box sep hΛ) reads (room_ok hI g box sep)
    simp only [laysT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨.cons ⟨rfl, fun hc => ?_⟩ i1, ?_⟩
    · have : ¬ (geoOf t l.W).r ≤ (ℓ : ℤ) := by simp only [geoOf]; unfold LayerView.W; omega
      exact (s2 this).1
    · have one : (Curve.Rates.buildT ℓ (legsOf l) (geoOf t l.W)).cost ≤ (selU W.n ω + 1) * (ω * (pts / ℓ) + ω + 1 + l.ps.size) := by
        by_cases c : ℓ < l.ps.size
        · have lam : Λ ≤ ω * (pts / ℓ) + ω := by
            have h1 : ℓ * Λ ≤ ω * pts := (Nat.mul_le_mul_right _ c.le).trans th
            have h2 : pts < ℓ * (pts / ℓ + 1) := Nat.lt_mul_div_succ _ (by omega)
            have h3 : ℓ * Λ ≤ ℓ * (ω * (pts / ℓ) + ω) := by
              calc ℓ * Λ ≤ ω * pts := h1
                _ ≤ ω * (ℓ * (pts / ℓ + 1)) := Nat.mul_le_mul_left _ h2.le
                _ = _ := by ring
            exact Nat.le_of_mul_le_mul_left h3 (by omega)
          have r : (geoOf t l.W).r.toNat = l.ps.size := by simp only [geoOf]; unfold LayerView.W; omega
          rw [r] at s1
          exact s1.trans (Nat.mul_le_mul (Nat.le_succ _) (by omega))
        · have : (geoOf t l.W).r ≤ (ℓ : ℤ) := by simp only [geoOf]; unfold LayerView.W; omega
          have : (Curve.Rates.buildT ℓ (legsOf l) (geoOf t l.W)).cost = 1 := by
            unfold Curve.Rates.buildT
            simp only [cost_bind, cost_tick, cost_ite, cost_pure, if_pos this]
          rw [this]; exact Nat.mul_pos (Nat.succ_pos _) (by omega)
      have e : (selU W.n ω + 1) * ((ls.length + 1) * (ω * (pts / ℓ) + ω + 2) + (l.ps.size + (ls.map fun l => l.ps.size).sum)) =
          (selU W.n ω + 1) * (ω * (pts / ℓ) + ω + 1 + l.ps.size) + (selU W.n ω + 1) * (ls.length * (ω * (pts / ℓ) + ω + 2) + (ls.map fun l => l.ps.size).sum) + (selU W.n ω + 1) := by ring
      rw [e]; omega

end RangeLIS.Short.Query
