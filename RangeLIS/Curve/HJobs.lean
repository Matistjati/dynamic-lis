import RangeLIS.Curve.HSplit

/-!
# Letter H, proofs 11: the jobs of the middle request, and the bound (3) for a failed offer

**Paper:** `thm:ordered-maxima`.  `fail_bound` belongs to `lem:potential`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

theorem loP_eq (bx : ι → LayerBox) (Y : Lay ι σ) : Y.pl bx = loP (bx Y.c) Y.l := rfl
theorem hiP_eq (bx : ι → LayerBox) (Y : Lay ι σ) : Y.pr bx = hiP (bx Y.c) Y.r := rfl

/-- The layer needs a trial. -/
abbrev Lay.On (bx : ι → LayerBox) (j s0 s1 : ℤ) (Y : Lay ι σ) : Prop := (bx Y.c).z0 ≤ j ∧ j ≤ (bx Y.c).z1 ∧ max s0 (bx Y.c).x0 ≤ min s1 (bx Y.c).x1

/-- Its box. -/
def Lay.box (bx : ι → LayerBox) (i s0 s1 : ℤ) (Y : Lay ι σ) : Ask ι := ⟨Y.c, i, max s0 (bx Y.c).x0, min s1 (bx Y.c).x1, Y.pl bx, Y.pr bx⟩

/-- Its job. -/
def jobOf (E : Reads ι σ) (bx : ι → LayerBox) (i s0 s1 : ℤ) (Y : Lay ι σ) : Job ι σ :=
  match Y.keep with
  | some k => ⟨Y.box bx i s0 s1, k.k, k.s, k.off⟩
  | none => ⟨Y.box bx i s0 s1, i, (E.start Y.c i).val, 0⟩

theorem jobOf_ask (bx : ι → LayerBox) (i s0 s1 : ℤ) (Y : Lay ι σ) : (jobOf E bx i s0 s1 Y).ask = Y.box bx i s0 s1 := by
  unfold jobOf; split <;> rfl

theorem jobs_spec {bx : ι → LayerBox} {jt : ℤ → ℤ} {i s0 s1 : ℤ} : ∀ ys : List (Lay ι σ), (∀ Y ∈ ys, Y.On bx (jt i) s0 s1 → (E.start Y.c i).cost ≤ pr) →
    (jobs E bx jt i s0 s1 ys).val = (ys.filter fun Y => Y.On bx (jt i) s0 s1).map (jobOf E bx i s0 s1) ∧ (jobs E bx jt i s0 s1 ys).cost ≤ ys.length * (pr + 1) + 1
  | [], _ => ⟨rfl, by simp [jobs]⟩
  | Y :: ys, h => by
    obtain ⟨a1, a2⟩ := jobs_spec ys fun Y' m => h Y' (List.mem_cons_of_mem _ m)
    have h0 := h Y List.mem_cons_self
    have e : (ys.length + 1) * (pr + 1) = ys.length * (pr + 1) + (pr + 1) := by ring
    rw [List.length_cons, e, List.filter_cons]
    unfold jobs
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    by_cases k : (bx Y.c).z0 ≤ jt i ∧ jt i ≤ (bx Y.c).z1 ∧ max s0 (bx Y.c).x0 ≤ min s1 (bx Y.c).x1
    · rw [if_pos k, if_pos k, if_pos (decide_eq_true k), List.map_cons, ← a1]
      unfold jobOf
      rcases Y.keep with - | q
      · simp only [val_bind, cost_bind, val_pure, cost_pure]
        exact ⟨rfl, by have := h0 k; omega⟩
      · simp only [val_pure, cost_pure]
        exact ⟨rfl, by omega⟩
    · rw [if_neg k, if_neg k, if_neg (by simpa using k), ← a1]
      exact ⟨rfl, by omega⟩

section

variable (h : G.Ok t) (hE : E.Good G I F pr) {lo hi i s0 s1 : ℤ} (l0 : 0 ≤ lo) (hb : hi ≤ G.b) (i1 : lo ≤ i) (i2 : i < hi) {Y : Lay ι σ} (hY : LayOk G I lo hi Y) (on : Y.On G.box (G.j i) s0 s1)
include h l0 hb i1 i2 hY

theorem LayOk.req (z : (G.box Y.c).z0 ≤ G.j i ∧ G.j i ≤ (G.box Y.c).z1) : G.Req Y.c i := ((h.range Y.c hY.vis).2.2.2 i (by omega) (by omega)).2 z

/-- A separator, or the end of the order, on both sides of the request: everything of the request is between them. -/
theorem LayOk.enclose {m : Sep} (hm : SepOk G Y.c m) (hi' : m.i = i) : (loP (G.box Y.c) Y.l ≤ m.p ∧ loQ (G.box Y.c) Y.l ≤ m.q) ∧ m.p ≤ hiP (G.box Y.c) Y.r ∧ m.q ≤ hiQ (G.box Y.c) Y.r := by
  have mp := hm.p
  have mq := hm.win.1.1
  unfold loP loQ hiP hiQ
  constructor
  · rcases e : Y.l with - | l
    · exact ⟨mp.1, mq.1⟩
    · obtain ⟨g1, g2⟩ := hY.l l e
      exact h.sep_mono hY.vis g1 hm (by omega)
  · rcases e : Y.r with - | r
    · exact ⟨mp.2, mq.2⟩
    · obtain ⟨g1, g2⟩ := hY.r r e
      exact h.sep_mono hY.vis hm g1 (by omega)

theorem LayOk.pivots : (G.box Y.c).p0 ≤ Y.pl G.box ∧ Y.pl G.box ≤ Y.pr G.box ∧ Y.pr G.box ≤ (G.box Y.c).p1 := by
  rw [loP_eq, hiP_eq]
  unfold loP hiP
  rcases e : Y.l with - | l <;> rcases e' : Y.r with - | r <;> simp only [Option.elim_none, Option.elim_some]
  · exact ⟨le_rfl, hY.piv, le_rfl⟩
  · obtain ⟨g1, g2⟩ := hY.r r e'
    exact ⟨le_rfl, g1.p.1, g1.p.2⟩
  · obtain ⟨g1, g2⟩ := hY.l l e
    exact ⟨g1.p.1, g1.p.2, le_rfl⟩
  · obtain ⟨g1, g2⟩ := hY.l l e
    obtain ⟨g3, g4⟩ := hY.r r e'
    exact ⟨g1.p.1, (h.sep_mono hY.vis g1 g3 (by omega)).1, g3.p.2⟩

include hE on

theorem jobOf_ok : JobOk G I (jobOf E G.box i s0 s1 Y) := by
  have rq := hY.req h l0 hb i1 i2 ⟨on.1, on.2.1⟩
  have a := jobOf_ask (E := E) G.box i s0 s1 Y
  have pv := hY.pivots h l0 hb i1 i2
  obtain ⟨X1, X2, X3⟩ := h.cellX Y.c hY.vis
  refine ⟨by rw [a]; exact hY.vis, by rw [a]; exact rq, ?_, by rw [a]; exact ⟨le_max_right _ _, on.2.2, min_le_right _ _⟩, by rw [a]; exact pv, ?_⟩
  · rw [a]
    rcases e : Y.keep with - | k
    · unfold jobOf; rw [e]; exact rq
    · have kp := hY.keep
      rw [e] at kp
      rcases el : Y.l with - | l
      · rw [el] at kp; exact kp.elim
      rcases er : Y.r with - | r
      · rw [el, er] at kp; exact kp.elim
      rw [el, er] at kp
      obtain ⟨b, s, O, S, kk, -⟩ := kp
      unfold jobOf; rw [e]
      show G.Req Y.c k.k
      rw [kk]
      rcases O with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (hY.r _ er).1.req
      · exact (hY.l _ el).1.req
  · rw [a]
    rcases e : Y.keep with - | k
    · unfold jobOf; rw [e]
      exact ⟨_, (hE.start Y.c hY.vis i rq.1 rq.2).1, fun p _ _ => add_zero _, Or.inl ⟨rfl, fun p _ _ => add_zero _⟩⟩
    · have kp := hY.keep
      rw [e] at kp
      rcases el : Y.l with - | l
      · rw [el] at kp; exact kp.elim
      rcases er : Y.r with - | r
      · rw [el, er] at kp; exact kp.elim
      rw [el, er] at kp
      obtain ⟨b, s, O, S, kk, w, w1, w2, w3⟩ := kp
      obtain ⟨g1, g2⟩ := hY.l l el
      obtain ⟨g3, g4⟩ := hY.r r er
      have e1 : Y.pl G.box = l.p := by unfold Lay.pl; rw [el]; rfl
      have e2 : Y.pr G.box = r.p := by unfold Lay.pr; rw [er]; rfl
      unfold jobOf; rw [e]
      refine ⟨w, w1, fun p p1 p2 => ?_, Or.inr ?_⟩
      · show w p + k.off = G.W Y.c k.k p
        rw [kk]; exact w2 p (e1 ▸ p1) (e2 ▸ p2)
      · show Excess (G.box Y.c) (G.leg Y.c).C0 w (Y.pl G.box) (Y.pr G.box) (G.j i) (G.j i) (-1)
        rw [e1, e2]
        intro x x1 x2
        obtain ⟨q1, q2, -⟩ := h.req hY.vis g1.req
        obtain ⟨q3, q4, -⟩ := h.req hY.vis g3.req
        exact w3 x ((h.ends l.i i q1 (by omega) (by omega)).trans x1) (x2.trans (h.ends i r.i (by omega) (by omega) q4))

omit hE in
/-- `θ` is at most what the whole change allows. -/
theorem theta_le {J : Job ι σ} (hJ : JobOk G I J) (p : ℤ) : Theta G J p ≤ G.W J.ask.c J.ask.i p - G.W J.ask.c J.k p + G.g J.ask.c J.ask.i p := by
  have : G.B J.ask.c J.ask.i J.ask.s0 J.ask.s1 p ≤ G.V J.ask.c J.ask.i p := mx_sub hJ.sites.1 hJ.sites.2.2 hJ.sites.2.1
  unfold Theta Group.Y Group.g; omega

/-- **(3)**: `λ ≤ load` if the offer of a failed test is at least the target. -/
theorem fail_bound {T : Trial ι σ} (hT : TrialOk G I T) (e : T.toJob = jobOf E G.box i s0 s1 Y) {lam p : ℤ} (p1 : (G.box Y.c).p0 ≤ p) (p2 : p ≤ (G.box Y.c).p1) (hp : T.k = i ∨ Y.pl G.box ≤ p ∧ p ≤ Y.pr G.box)
    (hv : G.O i + lam ≤ G.W Y.c T.k p + (G.leg Y.c).C0 p (G.j i) + T.m) : lam ≤ Y.load G i := by
  have rq := hY.req h l0 hb i1 i2 ⟨on.1, on.2.1⟩
  have rq' : (G.box Y.c).a ≤ i ∧ i < (G.box Y.c).e := rq
  obtain ⟨q, q1, q2, q3⟩ := hT.hit
  have tl := theta_le h l0 hb i1 i2 hY on hT.job q
  have a := jobOf_ask (E := E) G.box i s0 s1 Y
  have ea : T.ask = Y.box G.box i s0 s1 := by rw [← a, ← e]
  rw [q3] at tl
  rw [ea] at q1 q2 tl
  change Y.pl G.box ≤ q at q1
  change q ≤ Y.pr G.box at q2
  change T.m ≤ G.W Y.c i q - G.W Y.c T.k q + G.g Y.c i q at tl
  obtain ⟨P0, P1, P2⟩ := hY.pivots h l0 hb i1 i2
  unfold Lay.load loadOf
  rcases ek : Y.keep with - | k
  · -- meeting case
    have k0 : T.k = i := by rw [e]; unfold jobOf; rw [ek]
    rw [k0] at tl hv
    obtain ⟨z, hz⟩ := exists_first hY.piv (G.K Y.c i)
    have lq : loQ (G.box Y.c) Y.l ≤ z := by
      unfold loQ
      rcases el : Y.l with - | l
      · exact hz.1.1.1
      · obtain ⟨g1, g2⟩ := hY.l l el
        exact first_mono (h.K_rising hY.vis) g1.req.1 (by omega) (by omega) g1.win hz
    have rq2 : z ≤ hiQ (G.box Y.c) Y.r := by
      unfold hiQ
      rcases er : Y.r with - | r
      · exact hz.1.1.2
      · obtain ⟨g1, g2⟩ := hY.r r er
        exact first_mono (h.K_rising hY.vis) rq.1 (by omega) (by have := g1.req.2; omega) hz g1.win
    have u1 : loH (G.box Y.c) Y.l ≤ q := (min_le_left _ _).trans q1
    have v1 : q ≤ hiH (G.box Y.c) Y.r := q2.trans (le_max_left _ _)
    have r := h.trial_near hY.vis (lo := loH (G.box Y.c) Y.l) (hi := hiH (G.box Y.c) Y.r) (θ := T.m) rq p1 p2 hz ((min_le_right _ _).trans lq) (rq2.trans (le_max_right _ _)) u1 v1 (by omega) (by unfold Group.K; omega)
    have o := oscN_eq (f := G.g Y.c i) (u1.trans v1)
    unfold chOf
    rw [if_pos rq']
    push_cast
    omega
  · -- disjoint case
    have kp := hY.keep
    rw [ek] at kp
    rcases el : Y.l with - | l
    · rw [el] at kp; exact kp.elim
    rcases er : Y.r with - | r
    · rw [el, er] at kp; exact kp.elim
    rw [el, er] at kp
    obtain ⟨b, s, O, S, kk, -⟩ := kp
    obtain ⟨g1, g2⟩ := hY.l l el
    obtain ⟨g3, g4⟩ := hY.r r er
    have e1 : Y.pl G.box = l.p := by unfold Lay.pl; rw [el]; rfl
    have e2 : Y.pr G.box = r.p := by unfold Lay.pr; rw [er]; rfl
    obtain ⟨⟨hb', hs⟩, n1, n2, n3, n4, lp, -⟩ := Orient.ok h hY.vis g1 g3 (by omega) O
    have k0 : T.k = b.i := by rw [e]; unfold jobOf; rw [ek]; exact kk
    rw [e1] at q1
    rw [e2] at q2
    rw [k0] at tl hv
    have p12 : l.p ≤ p ∧ p ≤ r.p := by
      rcases hp with hp | hp
      · exfalso; rcases O with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      · rwa [e1, e2] at hp
    have r' := h.trial_far hY.vis hb' hs S (θ := T.m) rq (by omega) (by omega) p12.1 p12.2 q1 q2 tl hv
    have pt := Orient.pot h hY.vis g1 g3 (by omega) O S k
    have o := oscN_eq (f := G.g Y.c i) lp
    have ch : chOf G Y.c i (some l) (some r) (some k) = oscN l.p r.p (G.g Y.c i) := by unfold chOf; rw [if_pos rq']; rfl
    rw [ch]
    push_cast
    omega

end

end RangeLIS.Curve.High
