import RangeLIS.Curve.HOffer

/-!
# Letter H, proofs 6: the inequalities of one block (H4–H6), with the potential of right (13.11)

**Paper:** `thm:ordered-maxima`, `lem:star`, `lem:potential`.  `phi_nonneg` is in `lem:potential`; `phi_split` belongs to `lem:potential`.

`dfc = U_i - K_i(p)`: the deficit.  A disjoint block has a *base* `b` (the separator whose name the private optimizer has) and the other separator `s`; `phi = d_s - d_b + osc_P g_b`.
Forward (`q_r < p_l`): `b = r`; reverse (`p_r < q_l`): `b = l`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι : Type} {G : Group ι} {t : ℕ} {c : ι}

/-- `d_i(p) = U_i - K_i(p)` for the maximum `U_i` of the old search. -/
def Group.dfc (G : Group ι) (c : ι) (i p : ℤ) : ℤ := mx (G.box c).p0 (G.box c).p1 (G.K c i) - G.K c i p

/-- A right separator: its first contact is one of the true least winning site, and `q` is the first winner of the old search. -/
structure SepOk (G : Group ι) (c : ι) (m : Sep) : Prop where
  req : G.Req c m.i
  hit : ∃ x, G.Win m.i x ∧ G.In c m.i x ∧ G.First c m.i x m.p
  win : First (G.box c).p0 (G.box c).p1 (G.K c m.i) m.q

theorem SepOk.p {m : Sep} (h : SepOk G c m) : (G.box c).p0 ≤ m.p ∧ m.p ≤ (G.box c).p1 := by
  obtain ⟨x, -, -, q⟩ := h.hit
  exact ⟨q.1.1, q.1.2.1⟩

/-- (1), the first half: `K_i(p) + g_i(p) ≤ O_i`. -/
theorem Group.Ok.le_O (h : G.Ok t) (hc : c ∈ G.vis) {i p : ℤ} (hi : G.Req c i) (h1 : (G.box c).p0 ≤ p) (h2 : p ≤ (G.box c).p1) : G.K c i p + G.g c i p ≤ G.O i := by
  obtain ⟨X1, X2, X3⟩ := h.cellX c hc
  obtain ⟨-, -, z1, z2⟩ := h.req hc hi
  obtain ⟨x, x1, x2, e⟩ := mx_mem (f := fun x => G.f i x + (G.leg c).A x p) X2
  have a := h.below c hc i x p ⟨x1, x2, z1, z2⟩ h1 h2
  have b := le_mx (f := G.goal i) (X1.trans x1) (x2.trans X3)
  have k : G.K c i p + G.g c i p = G.V c i p + (G.leg c).C p (G.j i) := by unfold Group.K Group.g; ring
  rw [k]
  unfold Group.V Group.O
  unfold Group.goal at b ⊢
  omega

/-- (1), the second half: equality at a first contact of a winning pair. -/
theorem Group.Ok.eq_O (h : G.Ok t) (hc : c ∈ G.vis) {m : Sep} (hm : SepOk G c m) : G.K c m.i m.p + G.g c m.i m.p = G.O m.i := by
  refine le_antisymm (h.le_O hc hm.req hm.p.1 hm.p.2) ?_
  obtain ⟨x, w, ⟨i1, i2, i3, i4⟩, ⟨-, -, e⟩, -⟩ := hm.hit
  have k : G.K c m.i m.p + G.g c m.i m.p = G.V c m.i m.p + (G.leg c).C m.p (G.j m.i) := by unfold Group.K Group.g; ring
  have b := le_mx (f := fun x => G.f m.i x + (G.leg c).A x m.p) i1 i2
  have o := w.1.eq
  rw [k]
  unfold Group.V Group.O
  unfold Group.goal at o ⊢
  omega

section

variable (h : G.Ok t) (hc : c ∈ G.vis)
include h hc

theorem Group.Ok.C0_use {i i' p p' : ℤ} (hi : G.Req c i) (hi' : G.Req c i') (h1 : i ≤ i') (h2 : (G.box c).p0 ≤ p) (h3 : p ≤ p') (h4 : p' ≤ (G.box c).p1) :
    (G.leg c).C0 p' (G.j i) + (G.leg c).C0 p (G.j i') ≤ (G.leg c).C0 p (G.j i) + (G.leg c).C0 p' (G.j i') := by
  obtain ⟨a1, a2, a3, a4⟩ := h.req hc hi
  obtain ⟨b1, b2, b3, b4⟩ := h.req hc hi'
  have := Rising.use (h.second c hc).2 h2 h3 h4 a3 (h.ends i i' a1 h1 b2) b4
  omega

theorem Group.Ok.W_use {i i' p p' : ℤ} (hi : G.Req c i) (hi' : G.Req c i') (h1 : i ≤ i') (h2 : (G.box c).p0 ≤ p) (h3 : p ≤ p') (h4 : p' ≤ (G.box c).p1) :
    G.W c i p' + G.W c i' p ≤ G.W c i p + G.W c i' p' := by
  have := Rising.use (h.W_rising hc) hi.1 h1 (by have := hi'.2; omega) h2 h3 h4
  omega

/-- First contacts and first old winners do not decrease with the request. -/
theorem Group.Ok.sep_mono {m m' : Sep} (hm : SepOk G c m) (hm' : SepOk G c m') (hi : m.i ≤ m'.i) : m.p ≤ m'.p ∧ m.q ≤ m'.q := by
  refine ⟨?_, first_mono (h.K_rising hc) hm.req.1 hi (by have := hm'.req.2; omega) hm.win hm'.win⟩
  obtain ⟨x, w, ⟨i1, i2, i3, i4⟩, ⟨p1, p2, e⟩, f⟩ := hm.hit
  obtain ⟨x', w', ⟨i1', i2', i3', i4'⟩, ⟨p1', p2', e'⟩, f'⟩ := hm'.hit
  obtain ⟨a1, a2, -⟩ := h.req hc hm.req
  obtain ⟨b1, b2, -⟩ := h.req hc hm'.req
  by_contra k
  have xx : x ≤ x' := first_mono (Rising.add h.f h.T) a1 hi (by omega) w w'
  have r1 := Rising.use (h.first c hc).1 i1 xx i2' p1' (not_le.1 k).le p2
  have r2 := Rising.use (h.second c hc).1 p1' (not_le.1 k).le p2 i3 (h.ends _ _ a1 hi b2) i4'
  have l1 := h.below c hc m.i x m'.p ⟨i1, i2, i3, i4⟩ p1' p2'
  have l2 := h.below c hc m'.i x' m.p ⟨i1', i2', i3', i4'⟩ p1 p2
  exact k (f m'.p ⟨p1', p2', by omega⟩)

/-- **(*)**: if `s` is before the base `b` and `q_b ≤ p_s`, or behind it and `p_s ≤ q_b`, then `K_b(p) - K_b(p_s) ≤ d_s - d_b + osc g_b`. -/
theorem Group.Ok.star {b s : Sep} {lo hi p : ℤ} (hb : SepOk G c b) (hs : SepOk G c s) (far : (s.i ≤ b.i ∧ b.q ≤ s.p) ∨ (b.i ≤ s.i ∧ s.p ≤ b.q)) (h1 : (G.box c).p0 ≤ lo) (h2 : hi ≤ (G.box c).p1) (b1 : lo ≤ b.p) (b2 : b.p ≤ hi) (p1 : lo ≤ p) (p2 : p ≤ hi) :
    G.K c b.i p - G.K c b.i s.p ≤ G.dfc c s.i s.p - G.dfc c b.i b.p + osc lo hi (G.g c b.i) := by
  have e1 := h.le_O hc hb.req (h1.trans p1) (p2.trans h2)
  have e2 := h.eq_O hc hb
  have e3 := sub_le_osc (f := G.g c b.i) b1 b2 p1 p2
  have e4 := hb.win.1.eq
  have e5 := le_mx (f := G.K c s.i) hb.win.1.1.1 hb.win.1.1.2
  have e6 : G.K c b.i b.q + G.K c s.i s.p ≤ G.K c b.i s.p + G.K c s.i b.q := by
    rcases far with ⟨a, d⟩ | ⟨a, d⟩
    · have := Rising.use (h.K_rising hc) hs.req.1 a (by have := hb.req.2; omega) hb.win.1.1.1 d hs.p.2
      omega
    · have := Rising.use (h.K_rising hc) hb.req.1 a (by have := hs.req.2; omega) hs.p.1 d hb.win.1.1.2
      omega
  unfold Group.dfc
  omega

omit h hc in
/-- The base `b`, the other separator `s`, and the interval `P = [lo, hi]` between their contacts. -/
def Side (b s : Sep) (lo hi : ℤ) : Prop := (s.p = lo ∧ b.p = hi ∧ s.i ≤ b.i ∧ b.q < s.p) ∨ (b.p = lo ∧ s.p = hi ∧ b.i ≤ s.i ∧ s.p < b.q)

omit h hc in
/-- The potential of a disjoint block. -/
def Group.phi (G : Group ι) (c : ι) (b s : Sep) (lo hi : ℤ) : ℤ := G.dfc c s.i s.p - G.dfc c b.i b.p + osc lo hi (G.g c b.i)

omit h hc in
theorem Side.far {b s : Sep} {lo hi : ℤ} (S : Side b s lo hi) : (s.i ≤ b.i ∧ b.q ≤ s.p) ∨ (b.i ≤ s.i ∧ s.p ≤ b.q) := S.imp (fun S => ⟨S.2.2.1, S.2.2.2.le⟩) fun S => ⟨S.2.2.1, S.2.2.2.le⟩

variable {b s : Sep} {lo hi : ℤ} (hb : SepOk G c b) (hs : SepOk G c s) (S : Side b s lo hi)
include hb hs S

theorem Group.Ok.range_P : (G.box c).p0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (G.box c).p1 ∧ (lo ≤ b.p ∧ b.p ≤ hi) ∧ lo ≤ s.p ∧ s.p ≤ hi := by
  have a1 := hb.p
  have a2 := hs.p
  have : lo ≤ hi := by
    rcases S with ⟨e1, e2, e3, -⟩ | ⟨e1, e2, e3, -⟩
    · have := (h.sep_mono hc hs hb e3).1; omega
    · have := (h.sep_mono hc hb hs e3).1; omega
  rcases S with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> omega

theorem Group.Ok.phi_nonneg : 0 ≤ G.phi c b s lo hi := by
  obtain ⟨r1, -, r2, r3, r4⟩ := h.range_P hc hb hs S
  have := h.star hc hb hs S.far r1 r2 r3.1 r3.2 r4.1 r4.2
  unfold Group.phi; omega

/-- **(3), disjoint case.**  `p`: the pivot of the failed offer, `q`: the pivot of the maximum of `θ`. -/
theorem Group.Ok.trial_far {i p q θ lam : ℤ} (hr : G.Req c i) (i1 : min b.i s.i ≤ i) (i2 : i ≤ max b.i s.i) (p1 : lo ≤ p) (p2 : p ≤ hi) (q1 : lo ≤ q) (q2 : q ≤ hi)
    (hθ : θ ≤ G.W c i q - G.W c b.i q + G.g c i q) (hv : G.O i + lam ≤ G.W c b.i p + (G.leg c).C0 p (G.j i) + θ) : lam ≤ G.phi c b s lo hi + osc lo hi (G.g c i) := by
  obtain ⟨r1, -, r2, r3, r4⟩ := h.range_P hc hb hs S
  have a1 := h.star hc hb hs S.far r1 r2 r3.1 r3.2 p1 p2
  have a2 := h.le_O hc hr (r1.trans r4.1) (r4.2.trans r2)
  have a3 := sub_le_osc (f := G.g c i) q1 q2 r4.1 r4.2
  unfold Group.phi
  rcases S with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · have b1 := h.C0_use hc hr hb.req (by omega) (r1.trans r4.1) (by omega : s.p ≤ p) (p2.trans r2)
    have b2 := h.W_use hc hr hb.req (by omega) (r1.trans r4.1) (by omega : s.p ≤ q) (q2.trans r2)
    unfold Group.K at a1 a2
    omega
  · have b1 := h.C0_use hc hb.req hr (by omega) (r1.trans p1) (by omega : p ≤ s.p) (r4.2.trans r2)
    have b2 := h.W_use hc hb.req hr (by omega) (r1.trans q1) (by omega : q ≤ s.p) (r4.2.trans r2)
    unfold Group.K at a1 a2
    omega

/-! ### (4) and the division of a block -/

variable {m : Sep} (hm : SepOk G c m) (m1 : min b.i s.i ≤ m.i) (m2 : m.i ≤ max b.i s.i)
include hm m1 m2

/-- The two children: the base of the one away from `b` is `m`, the other keeps `b`. -/
theorem Group.Ok.sides : ((s.p = lo ∧ b.p = hi ∧ Side m s lo m.p ∧ Side b m m.p hi ∧ s.i ≤ m.i ∧ m.i ≤ b.i) ∨ (b.p = lo ∧ s.p = hi ∧ Side m s m.p hi ∧ Side b m lo m.p ∧ b.i ≤ m.i ∧ m.i ≤ s.i)) ∧ lo ≤ m.p ∧ m.p ≤ hi := by
  rcases S with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · have a := h.sep_mono hc hs hm (by omega)
    have d := h.sep_mono hc hm hb (by omega)
    exact ⟨Or.inl ⟨e1, e2, Or.inl ⟨e1, rfl, by omega, by omega⟩, Or.inl ⟨rfl, e2, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
  · have a := h.sep_mono hc hb hm (by omega)
    have d := h.sep_mono hc hm hs (by omega)
    exact ⟨Or.inr ⟨e1, e2, Or.inr ⟨rfl, e2, by omega, by omega⟩, Or.inr ⟨e1, rfl, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩

/-- **The potential of the two children.** -/
theorem Group.Ok.phi_split {u v u' v' : ℤ} (h1 : lo ≤ u) (h2 : u ≤ v) (h3 : v ≤ hi) (h1' : lo ≤ u') (h2' : u' ≤ v') (h3' : v' ≤ hi) : G.phi c m s u v + G.phi c b m u' v' ≤ G.phi c b s lo hi + osc lo hi (G.g c m.i) := by
  have := osc_sub (f := G.g c m.i) h1 h3 h2
  have := osc_sub (f := G.g c b.i) h1' h3' h2'
  unfold Group.phi; omega

/-- `d_m ≤ d_s + osc_P g_m` -/
theorem Group.Ok.dfc_mid : G.dfc c m.i m.p - G.dfc c b.i b.p + osc lo hi (G.g c b.i) ≤ G.phi c b s lo hi + osc lo hi (G.g c m.i) := by
  obtain ⟨r1, r0, r2, r3, r4⟩ := h.range_P hc hb hs S
  obtain ⟨d, q1, q2⟩ := h.sides hc hb hs S hm m1 m2
  rcases d with ⟨-, -, d, -, -⟩ | ⟨-, -, d, -, -⟩
  · have a := h.phi_nonneg hc hm hs d
    have := osc_sub (f := G.g c m.i) (le_refl lo) q2 q1
    unfold Group.phi at a ⊢; omega
  · have a := h.phi_nonneg hc hm hs d
    have := osc_sub (f := G.g c m.i) q1 (le_refl hi) q2
    unfold Group.phi at a ⊢; omega

/-- **(4), the variation** of `W_m - W_b` between the contacts of `s` and `m`. -/
theorem Group.Ok.rename_var : (((G.W c m.i m.p - G.W c b.i m.p) - (G.W c m.i s.p - G.W c b.i s.p)).natAbs : ℤ) ≤ G.phi c b s lo hi + osc lo hi (G.g c m.i) := by
  obtain ⟨r1, -, r2, r3, r4⟩ := h.range_P hc hb hs S
  obtain ⟨d, q1, q2⟩ := h.sides hc hb hs S hm m1 m2
  have a1 := h.star hc hb hs S.far r1 r2 r3.1 r3.2 q1 q2
  have a2 := h.le_O hc hm.req (r1.trans r4.1) (r4.2.trans r2)
  have a3 := h.eq_O hc hm
  have a4 := sub_le_osc (f := G.g c m.i) q1 q2 r4.1 r4.2
  unfold Group.phi
  have a5 := osc_nonneg (f := G.g c m.i) (q1.trans q2)
  have a6 := h.phi_nonneg hc hb hs S
  unfold Group.phi at a6
  rcases d with ⟨e1, e2, -, -, e3, e4⟩ | ⟨e1, e2, -, -, e3, e4⟩
  · have b1 := h.C0_use hc hm.req hb.req e4 (r1.trans r4.1) (by omega : s.p ≤ m.p) (q2.trans r2)
    have b2 := h.W_use hc hm.req hb.req e4 (r1.trans r4.1) (by omega : s.p ≤ m.p) (q2.trans r2)
    unfold Group.K at a1 a2 a3
    omega
  · have b1 := h.C0_use hc hb.req hm.req e3 (r1.trans q1) (by omega : m.p ≤ s.p) (r4.2.trans r2)
    have b2 := h.W_use hc hb.req hm.req e3 (r1.trans q1) (by omega : m.p ≤ s.p) (r4.2.trans r2)
    unfold Group.K at a1 a2 a3
    omega

end

end RangeLIS.Curve.High
