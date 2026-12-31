import RangeLIS.Curve.HBlock

/-!
# Letter H, proofs 7: what the exterior of a new interval can gain, and the bounds of the meeting case

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι : Type} {G : Group ι} {t : ℕ} {c : ι}

/-- The interval gets smaller. -/
theorem Excess.sub {B : LayerBox} {C : Mat} {w : ℤ → ℤ} {lo hi u v lo' hi' u' v' D : ℤ} (h : Excess B C w lo hi u v (-1)) (hD : 0 ≤ D) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) (h3 : u ≤ u') (h4 : v' ≤ v)
    (H : ∀ x, u' ≤ x → x ≤ v' → ∀ p, lo ≤ p → p ≤ hi → (p < lo' ∨ hi' < p) → ∃ p', lo' ≤ p' ∧ p' ≤ hi' ∧ w p + C p x ≤ w p' + C p' x + D) : Excess B C w lo' hi' u' v' D := by
  intro x x1 x2 p p1 p2 o
  by_cases k : lo ≤ p ∧ p ≤ hi
  · exact H x x1 x2 p k.1 k.2 o
  · obtain ⟨q, q1, q2, q3⟩ := h x (h3.trans x1) (x2.trans h4) p p1 p2 (by omega)
    by_cases k' : lo' ≤ q ∧ q ≤ hi'
    · exact ⟨q, k'.1, k'.2, by omega⟩
    · obtain ⟨p', a1, a2, a3⟩ := H x x1 x2 q q1 q2 (by omega)
      exact ⟨p', a1, a2, by omega⟩

/-- Other weights whose differences grow by at most `e`. -/
theorem Excess.shift {B : LayerBox} {C : Mat} {w w' : ℤ → ℤ} {lo hi u v D e : ℤ} (h : Excess B C w lo hi u v D) (hhi : hi ≤ B.p1) (H : ∀ p q, p ≤ B.p1 → q ≤ B.p1 → w' p - w' q ≤ w p - w q + e) : Excess B C w' lo hi u v (D + e) := by
  intro x x1 x2 p p1 p2 o
  obtain ⟨q, q1, q2, q3⟩ := h x x1 x2 p p1 p2 o
  have := H p q p2 (q2.trans hhi)
  exact ⟨q, q1, q2, by omega⟩

theorem Excess.le {B : LayerBox} {C : Mat} {w : ℤ → ℤ} {lo hi u v D D' : ℤ} (h : Excess B C w lo hi u v D) (hD : D ≤ D') : Excess B C w lo hi u v D' := fun x x1 x2 p p1 p2 o => by
  obtain ⟨q, q1, q2, q3⟩ := h x x1 x2 p p1 p2 o
  exact ⟨q, q1, q2, by omega⟩

theorem Group.dfc_nonneg {i p : ℤ} (h1 : (G.box c).p0 ≤ p) (h2 : p ≤ (G.box c).p1) : 0 ≤ G.dfc c i p := by
  have := le_mx (f := G.K c i) h1 h2
  unfold Group.dfc; omega

section

variable (h : G.Ok t) (hc : c ∈ G.vis)
include h hc

theorem Group.Ok.C0_at {x x' p p' : ℤ} (h1 : (G.box c).z0 ≤ x) (h2 : x ≤ x') (h3 : x' ≤ (G.box c).z1) (h4 : (G.box c).p0 ≤ p) (h5 : p ≤ p') (h6 : p' ≤ (G.box c).p1) :
    (G.leg c).C0 p' x + (G.leg c).C0 p x' ≤ (G.leg c).C0 p x + (G.leg c).C0 p' x' := by
  have := Rising.use (h.second c hc).2 h4 h5 h6 h1 h2 h3
  omega

/-- The two exterior sides of a separator `m` at a terminal `x` behind it (`p < p_m`) or before it (`p > p_m`), with weights `W_k` of a name `k` on the same side as `x`. -/
theorem Group.Ok.side_loss {m : Sep} (hm : SepOk G c m) {k x p : ℤ} (hk : G.Req c k) (x0 : (G.box c).z0 ≤ x) (x1 : x ≤ (G.box c).z1) (p0 : (G.box c).p0 ≤ p) (p1 : p ≤ (G.box c).p1)
    (o : (p ≤ m.p ∧ m.i ≤ k ∧ G.j m.i ≤ x) ∨ (m.p ≤ p ∧ k ≤ m.i ∧ x ≤ G.j m.i)) : G.W c k p + (G.leg c).C0 p x ≤ G.W c k m.p + (G.leg c).C0 m.p x + (G.K c m.i p - G.K c m.i m.p) := by
  obtain ⟨-, -, z1, z2⟩ := h.req hc hm.req
  have r := hm.p
  unfold Group.K
  rcases o with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · have b1 := h.C0_at hc z1 a3 x1 p0 a1 r.2
    have b2 := h.W_use hc hm.req hk a2 p0 a1 r.2
    omega
  · have b1 := h.C0_at hc x0 a3 z2 r.1 a1 p1
    have b2 := h.W_use hc hk hm.req a2 r.1 a1 p1
    omega

/-- At a separator another pivot is worse up to the oscillation. -/
theorem Group.Ok.sep_loss {m : Sep} (hm : SepOk G c m) {lo hi p : ℤ} (p0 : (G.box c).p0 ≤ lo) (p1 : hi ≤ (G.box c).p1) (q1 : lo ≤ m.p) (q2 : m.p ≤ hi) (h1 : lo ≤ p) (h2 : p ≤ hi) : G.K c m.i p - G.K c m.i m.p ≤ osc lo hi (G.g c m.i) := by
  have := h.le_O hc hm.req (p0.trans h1) (h2.trans p1)
  have := h.eq_O hc hm
  have := sub_le_osc (f := G.g c m.i) q1 q2 h1 h2
  omega

/-- `d_m ≤ osc g_m` on an interval that contains the first contact and the old winner. -/
theorem Group.Ok.dfc_hull {m : Sep} (hm : SepOk G c m) {lo hi : ℤ} (p0 : (G.box c).p0 ≤ lo) (p1 : hi ≤ (G.box c).p1) (q1 : lo ≤ m.p) (q2 : m.p ≤ hi) (h1 : lo ≤ m.q) (h2 : m.q ≤ hi) : G.dfc c m.i m.p ≤ osc lo hi (G.g c m.i) := by
  have := h.sep_loss hc hm p0 p1 q1 q2 h1 h2
  have := hm.win.1.eq
  unfold Group.dfc; omega

/-- **(3), meeting case**: the old optimizer of the request itself, `q` its first winner. -/
theorem Group.Ok.trial_near {i p q q' θ lam lo hi : ℤ} (hr : G.Req c i) (p1 : (G.box c).p0 ≤ p) (p2 : p ≤ (G.box c).p1) (hq' : High.First (G.box c).p0 (G.box c).p1 (G.K c i) q') (a1 : lo ≤ q') (a2 : q' ≤ hi) (q1 : lo ≤ q) (q2 : q ≤ hi)
    (hθ : θ ≤ G.g c i q) (hv : G.O i + lam ≤ G.K c i p + θ) : lam ≤ osc lo hi (G.g c i) := by
  have b1 := h.le_O hc hr hq'.1.1.1 hq'.1.1.2
  have b2 := hq'.1.2 p p1 p2
  have b3 := sub_le_osc (f := G.g c i) q1 q2 a1 a2
  omega

variable {b s : Sep} {lo hi : ℤ} (hb : SepOk G c b) (hs : SepOk G c s) (S : Side b s lo hi)
include hb hs S

/-- **The first disjoint interval**: the old optimizer of `b` on all pivots. -/
theorem Group.Ok.ex_start : Excess (G.box c) (G.leg c).C0 (G.W c b.i) lo hi (G.j (min b.i s.i)) (G.j (max b.i s.i)) (G.dfc c b.i b.p + G.dfc c s.i s.p) := by
  obtain ⟨r1, r0, r2, r3, r4⟩ := h.range_P hc hb hs S
  obtain ⟨-, -, z1, z2⟩ := h.req hc hb.req
  obtain ⟨-, -, z1', z2'⟩ := h.req hc hs.req
  have n1 := G.dfc_nonneg (i := b.i) hb.p.1 hb.p.2
  have n2 := G.dfc_nonneg (i := s.i) hs.p.1 hs.p.2
  intro x x1 x2 p p1 p2 o
  have f1 : ∀ m, SepOk G c m → G.K c m.i p - G.K c m.i m.p ≤ G.dfc c m.i m.p := fun m _ => by
    have := le_mx (f := G.K c m.i) p1 p2
    unfold Group.dfc; omega
  have g1 := f1 b hb
  have g2 := f1 s hs
  rcases S with ⟨e1, e2, e3, -⟩ | ⟨e1, e2, e3, -⟩
  · rw [min_eq_right e3] at x1
    rw [max_eq_left e3] at x2
    rcases o with o | o
    · have := h.side_loss hc hs hb.req (z1'.trans x1) (x2.trans z2) p1 p2 (Or.inl ⟨by omega, e3, x1⟩)
      exact ⟨s.p, r4.1, r4.2, by omega⟩
    · have := h.side_loss hc hb hb.req (z1'.trans x1) (x2.trans z2) p1 p2 (Or.inr ⟨by omega, le_rfl, x2⟩)
      exact ⟨b.p, r3.1, r3.2, by omega⟩
  · rw [min_eq_left e3] at x1
    rw [max_eq_right e3] at x2
    rcases o with o | o
    · have := h.side_loss hc hb hb.req (z1.trans x1) (x2.trans z2') p1 p2 (Or.inl ⟨by omega, le_rfl, x1⟩)
      exact ⟨b.p, r3.1, r3.2, by omega⟩
    · have := h.side_loss hc hs hb.req (z1.trans x1) (x2.trans z2') p1 p2 (Or.inr ⟨by omega, e3, x2⟩)
      exact ⟨s.p, r4.1, r4.2, by omega⟩

variable {m : Sep} (hm : SepOk G c m) (m1 : min b.i s.i ≤ m.i) (m2 : m.i ≤ max b.i s.i)
  {w : ℤ → ℤ} {off : ℤ} (hw : ∀ p, lo ≤ p → p ≤ hi → w p + off = G.W c b.i p) (ex : Excess (G.box c) (G.leg c).C0 w lo hi (G.j (min b.i s.i)) (G.j (max b.i s.i)) (-1))
include hm m1 m2 hw ex

/-- **The child that keeps the name** `b`: its other separator is `m`. -/
theorem Group.Ok.ex_keep : Excess (G.box c) (G.leg c).C0 w (min b.p m.p) (max b.p m.p) (G.j (min b.i m.i)) (G.j (max b.i m.i)) (osc lo hi (G.g c m.i)) := by
  obtain ⟨r1, r0, r2, r3, r4⟩ := h.range_P hc hb hs S
  obtain ⟨d, q1, q2⟩ := h.sides hc hb hs S hm m1 m2
  obtain ⟨y1, y2, z1, z2⟩ := h.req hc hb.req
  obtain ⟨y1', y2', z1', z2'⟩ := h.req hc hs.req
  obtain ⟨u1, u2, v1, v2⟩ := h.req hc hm.req
  have low : G.j (min b.i s.i) ≤ G.j (min b.i m.i) := h.ends _ _ (by omega) (by omega) (by omega)
  have high : G.j (max b.i m.i) ≤ G.j (max b.i s.i) := h.ends _ _ (by omega) (by omega) (by omega)
  refine ex.sub (osc_nonneg r0) (by omega) (by omega) low high fun x x1 x2 p p1 p2 o => ⟨m.p, by omega, by omega, ?_⟩
  have a := h.sep_loss hc hm r1 r2 q1 q2 p1 p2
  have w1 := hw p p1 p2
  have w2 := hw m.p q1 q2
  rcases d with ⟨e1, e2, -, d, e3, e4⟩ | ⟨e1, e2, -, d, e3, e4⟩
  · rw [min_eq_right e4] at x1
    rw [max_eq_left e4] at x2
    have := h.side_loss hc hm hb.req (v1.trans x1) (x2.trans z2) (r1.trans p1) (p2.trans r2) (Or.inl ⟨by omega, e4, x1⟩)
    omega
  · rw [min_eq_left e3] at x1
    rw [max_eq_right e3] at x2
    have := h.side_loss hc hm hb.req (z1.trans x1) (x2.trans v2) (r1.trans p1) (p2.trans r2) (Or.inr ⟨by omega, e3, x2⟩)
    omega

/-- **The child with the new name** `m`: its other separator is `s`; before the change of the name. -/
theorem Group.Ok.ex_new : Excess (G.box c) (G.leg c).C0 w (min m.p s.p) (max m.p s.p) (G.j (min m.i s.i)) (G.j (max m.i s.i)) (G.phi c b s lo hi + osc lo hi (G.g c m.i)) := by
  obtain ⟨r1, r0, r2, r3, r4⟩ := h.range_P hc hb hs S
  obtain ⟨d, q1, q2⟩ := h.sides hc hb hs S hm m1 m2
  obtain ⟨y1, y2, z1, z2⟩ := h.req hc hb.req
  obtain ⟨y1', y2', z1', z2'⟩ := h.req hc hs.req
  obtain ⟨u1, u2, v1, v2⟩ := h.req hc hm.req
  have n1 := h.phi_nonneg hc hb hs S
  have n2 := osc_nonneg (f := G.g c m.i) r0
  have dm := h.dfc_mid hc hb hs S hm m1 m2
  have low : G.j (min b.i s.i) ≤ G.j (min m.i s.i) := h.ends _ _ (by omega) (by omega) (by omega)
  have high : G.j (max m.i s.i) ≤ G.j (max b.i s.i) := h.ends _ _ (by omega) (by omega) (by omega)
  have st : ∀ p, lo ≤ p → p ≤ hi → G.K c b.i p - G.K c b.i m.p ≤ G.dfc c m.i m.p - G.dfc c b.i b.p + osc lo hi (G.g c b.i) := fun p p1 p2 => by
    rcases d with ⟨-, -, -, d, -⟩ | ⟨-, -, -, d, -⟩ <;> exact h.star hc hb hm d.far r1 r2 r3.1 r3.2 p1 p2
  refine ex.sub (by omega) (by omega) (by omega) low high fun x x1 x2 p p1 p2 o => ⟨m.p, by omega, by omega, ?_⟩
  have a := st p p1 p2
  have w1 := hw p p1 p2
  have w2 := hw m.p q1 q2
  unfold Group.K at a
  rcases d with ⟨e1, e2, -, d, e3, e4⟩ | ⟨e1, e2, -, d, e3, e4⟩
  · rw [min_eq_right e3] at x1
    rw [max_eq_left e3] at x2
    have xb := x2.trans (h.ends _ _ u1 e4 y2)
    have := h.C0_at hc (z1'.trans x1) xb z2 hm.p.1 (by omega : m.p ≤ p) (p2.trans r2)
    omega
  · rw [min_eq_left e4] at x1
    rw [max_eq_right e4] at x2
    have xb := (h.ends _ _ y1 e3 u2).trans x1
    have := h.C0_at hc z1 xb (x2.trans z2') (r1.trans p1) (by omega : p ≤ m.p) hm.p.2
    omega

end

end RangeLIS.Curve.High
