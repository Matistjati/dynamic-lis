import RangeLIS.Curve.HRun

/-!
# Letter H, proofs 19: the price of one block at its depth

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {ι σ : Type} [DecidableEq ι] {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

/-- The mass of the layers of a block: one for each, and the loads. -/
def Node.mass (G : Group ι) (N : Node ι σ) : ℕ := sumL N.lay fun Y => 1 + Y.load G N.mid

/-- The variation of the known parts over the jobs. -/
def varJ (G : Group ι) (js : List (Job ι σ)) : ℕ := sumL js fun J => vary (Known G J) J.ask.lo J.ask.hi

theorem unitK_le (hp : 1 ≤ pr) : unitK L pr ≤ 4 * (pr * (L + 1)) ∧ childK L pr ≤ 52 * (pr * (L + 1)) ∧ pr ≤ pr * (L + 1) ∧ L * (pr + 1) ≤ 2 * (pr * (L + 1)) := by
  have a : L ≤ L * pr := Nat.le_mul_of_pos_right _ hp
  have e : pr * (L + 1) = L * pr + pr := by ring
  have b : unitK L pr = 2 * (L * pr) + 2 * L + pr + 2 := by unfold unitK; ring
  have c : L * (pr + 1) = L * pr + L := by ring
  unfold childK
  rw [b, e, c]
  omega

theorem mulb {u z a k p : ℕ} (h : u ≤ z) (h' : a ≤ k * p) : u * a ≤ k * (p * z) := (Nat.mul_le_mul h h').trans (le_of_eq (by ring))

theorem finish_two (bx : ι → LayerBox) (jt : ℤ → ℤ) (N : Node ι σ) (i v : ℤ) (o : Option (ℤ × ℤ)) (os : List (Offer ι σ)) (xs : List ℤ) : (finish E bx jt L N i v o os xs).val.2.length ≤ 2 := by
  unfold finish
  simp only [val_bind, val_pure]
  split_ifs <;> simp

section

variable (h : G.Ok t) (hE : E.Good G I F pr) (hp : 1 ≤ pr) {D miss d fuel : ℕ} (hD : G.Dense D miss) (hd : d ≤ D) (hfu : t * L < fuel)
  {w : Wk ι σ} (hN : NodeOk G I d w.N) (hf : ∀ Y ∈ w.N.lay, Fuel G L w.N.mid Y)
  (hrs : List.Forall₂ (fun J r => Splits (Known G J) J.ask.hi J.ask.lo r) (w.N.js E G.box G.j G.dl G.dh).val w.rs) (ho : G.Cand (w.N.slot G.dl G.dh) w.o)
include h hE hN

theorem js_eq : (w.N.js E G.box G.j G.dl G.dh).val = (w.N.lay.filter fun Y => Y.On G.box (G.j w.N.mid) (w.N.s0 G.dl) (w.N.s1 G.dh)).map (jobOf E G.box w.N.mid (w.N.s0 G.dl) (w.N.s1 G.dh)) ∧
    (w.N.js E G.box G.j G.dl G.dh).cost ≤ w.N.lay.length * (pr + 1) + 1 := by
  have m := Node.mid_rng hN
  have g := hN.rng
  exact jobs_spec w.N.lay fun Y hY on => by
    have rq := (hN.lay Y hY).req h g.1 g.2.2 m.1 m.2 ⟨on.1, on.2.1⟩
    exact (hE.start Y.c (hN.lay Y hY).vis _ rq.1 rq.2).2

theorem js_len : (w.N.js E G.box G.j G.dl G.dh).val.length ≤ w.N.lay.length := by
  rw [(js_eq h hE hN).1, List.length_map]; exact List.length_filter_le _ _

include hD hd hfu hf hrs ho

/-- What the rounds of the block give, before its sites are known. -/
theorem wk_offers : (∀ q ∈ w.ps E G.box G.j L G.dl G.dh fuel, AskOk G w.N q) ∧ ((w.ps E G.box G.j L G.dl G.dh fuel).map Ask.c).Nodup ∧ (w.v E G.box G.j L G.dl G.dh fuel).val.2.length ≤ (w.N.js E G.box G.j G.dl G.dh).val.length := by
  obtain ⟨t1, t2, -, -⟩ := node_trials h hE hN hf (js_eq h hE hN).1 hrs
  have tl : (w.ts E G.box G.j L G.dl G.dh).length = (w.N.js E G.box G.j G.dl G.dh).val.length := by
    have := congrArg List.length t2; rw [List.length_map] at this; exact this
  have jt := (node_jobs h hE hN (js_eq h hE hN).1).2
  obtain ⟨⟨s1, s2, -⟩, -⟩ := node_step h hE hD hd hN hf t1 (t2.trans (js_eq h hE hN).1) ho (fuel := fuel) (by
    have : (trials E L (w.N.js E G.box G.j G.dl G.dh).val w.rs).length * L ≤ t * L := Nat.mul_le_mul_right _ (by rw [show (trials E L (w.N.js E G.box G.j G.dl G.dh).val w.rs).length = _ from tl]; exact jt)
    omega)
  rw [t2] at s1
  refine ⟨fun q hq => ?_, ?_, by have := s1.length_le; rw [List.length_map] at this; exact this⟩
  · obtain ⟨x, x1, rfl⟩ := List.mem_map.1 hq
    have m := s1.subset (List.mem_map_of_mem (f := fun x : Offer ι σ => x.T.toJob) x1)
    rw [(js_eq h hE hN).1] at m
    obtain ⟨Y, y1, y2⟩ := List.mem_map.1 m
    obtain ⟨y3, y4⟩ := List.mem_filter.1 y1
    have ea : x.T.ask = Y.box G.box w.N.mid (w.N.s0 G.dl) (w.N.s1 G.dh) := by
      have := congrArg Job.ask y2; rw [jobOf_ask] at this; exact this.symm
    obtain ⟨p1, p2⟩ := s2 x x1
    refine ⟨Y, y3, of_decide_eq_true y4, ?_⟩
    rw [ea] at p1 p2
    unfold Offer.ask
    rw [ea]
    exact ⟨rfl, rfl, rfl, rfl, p1, le_rfl, p2⟩
  · have nd : ((w.N.js E G.box G.j G.dl G.dh).val.map fun J => J.ask.c).Nodup := by
      rw [(js_eq h hE hN).1, List.map_map]
      have : (w.N.lay.filter fun Y => Y.On G.box (G.j w.N.mid) (w.N.s0 G.dl) (w.N.s1 G.dh)).map ((fun J : Job ι σ => J.ask.c) ∘ jobOf E G.box w.N.mid (w.N.s0 G.dl) (w.N.s1 G.dh)) = (w.N.lay.filter fun Y => Y.On G.box (G.j w.N.mid) (w.N.s0 G.dl) (w.N.s1 G.dh)).map Lay.c :=
        List.map_congr_left fun Y _ => by show (jobOf E G.box _ _ _ Y).ask.c = _; rw [jobOf_ask]; rfl
      rw [this]
      exact hN.nodup.sublist (List.filter_sublist.map _)
    have e : (w.ps E G.box G.j L G.dl G.dh fuel).map Ask.c = ((w.v E G.box G.j L G.dl G.dh fuel).val.2.map fun x => x.T.toJob).map fun J => J.ask.c := by
      unfold Wk.ps; rw [List.map_map, List.map_map]; rfl
    rw [e]
    exact nd.sublist (s1.map _)

include hp

/-- **The step of the block and its own cost.** -/
theorem wk_step (hxs : List.Forall₂ (fun q x => First q.s0 q.s1 (fun x => G.f q.i x + (G.leg q.c).A x q.lo) x) (w.ps E G.box G.j L G.dl G.dh fuel) w.xs) :
    StepOk G I D miss d w.N (w.r E G.box G.j L G.dl G.dh fuel).val.1 (w.r E G.box G.j L G.dl G.dh fuel).val.2 ∧
      w.own E G.box G.j L G.dl G.dh fuel ≤ 200 * ((t + 1) * (L + 1) * (pr * (L + 1) * (1 + w.N.mass G + sumL w.rs List.length + varJ G (w.N.js E G.box G.j G.dl G.dh).val))) := by
  obtain ⟨j1, j2⟩ := js_eq h hE hN
  obtain ⟨t1, t2, t3, t4⟩ := node_trials h hE hN hf j1 hrs
  have tl : (w.ts E G.box G.j L G.dl G.dh).length = (w.N.js E G.box G.j G.dl G.dh).val.length := by
    have := congrArg List.length t2; rw [List.length_map] at this; exact this
  have jt := (node_jobs h hE hN j1).2
  have jm := js_len h hE hN
  have aL : (trials E L (w.N.js E G.box G.j G.dl G.dh).val w.rs).length * L ≤ t * L := Nat.mul_le_mul_right _ (by rw [show (trials E L (w.N.js E G.box G.j G.dl G.dh).val w.rs).length = _ from tl]; exact jt)
  obtain ⟨⟨s1, -, s3⟩, s4⟩ := node_step h hE hD hd hN hf t1 (t2.trans j1) ho (fuel := fuel) (by omega)
  obtain ⟨s5, s6⟩ := s4 w.xs hxs
  refine ⟨s5, ?_⟩
  have ol : (w.v E G.box G.j L G.dl G.dh fuel).val.2.length ≤ (w.N.js E G.box G.j G.dl G.dh).val.length := by
    rw [t2] at s1; have := s1.length_le; rw [List.length_map] at this; exact this
  have two := finish_two (E := E) (L := L) G.box G.j w.N w.N.mid (w.v E G.box G.j L G.dl G.dh fuel).val.1 w.o (w.v E G.box G.j L G.dl G.dh fuel).val.2 w.xs
  -- names
  set js := (w.N.js E G.box G.j G.dl G.dh).val with hjs
  set S := sumL w.N.lay (Lay.load G w.N.mid) with hS
  set m := w.N.lay.length with hm
  set R := sumL w.rs List.length with hR
  set V := varJ G js with hV
  have mass : w.N.mass G = m + S := by unfold Node.mass; rw [sumL_add, sumL_const]; omega
  obtain ⟨u1, u2, u3, u4⟩ := unitK_le (L := L) hp
  set P := pr * (L + 1) with hP
  set Z := 1 + w.N.mass G + R + V with hZ
  -- the offers
  have beta : sumL (trials E L js w.rs) (fun T => w.N.beta G T.ask.c) ≤ S := by
    have e1 : sumL (trials E L js w.rs) (fun T => w.N.beta G T.ask.c) = sumL ((trials E L js w.rs).map Trial.toJob) (fun J => w.N.beta G J.ask.c) := by rw [sumL_map]
    rw [e1, t2, j1, sumL_map]
    refine le_trans (sumL_le (g := Lay.load G w.N.mid) fun Y hY => ?_) (sumL_sublist List.filter_sublist)
    rw [jobOf_ask]
    exact (sumC_eq hN.nodup (List.mem_filter.1 hY).1).le
  have vars : sumL (trials E L js w.rs) (fun T => vary (Known G T.toJob) T.ask.lo T.ask.hi) = V := by
    have : varJ G js = sumL ((trials E L js w.rs).map Trial.toJob) fun J => vary (Known G J) J.ask.lo J.ask.hi := by rw [t2]; rfl
    rw [hV, this, sumL_map]
  have offs : sumL (trials E L js w.rs) (fun T => offK G L pr (w.N.beta G) T + 4) = (sumL (trials E L js w.rs) (fun T => T.cuts.length) + js.length) * (4 * pr + 4) + (sumL (trials E L js w.rs) (fun T => w.N.beta G T.ask.c) * 10 + js.length * 5 + V * 4) * unitK L pr + js.length * 4 := by
    have tl' : (trials E L js w.rs).length = js.length := tl
    have a : ∀ T : Trial ι σ, offK G L pr (w.N.beta G) T = (T.cuts.length + 1) * (4 * pr + 4) + (w.N.beta G T.ask.c * 10 + 5 + vary (Known G T.toJob) T.ask.lo T.ask.hi * 4) * unitK L pr := fun T => by unfold offK; ring
    have b : sumL (trials E L js w.rs) (fun T => w.N.beta G T.ask.c * 10 + 5 + vary (Known G T.toJob) T.ask.lo T.ask.hi * 4) = sumL (trials E L js w.rs) (fun T => w.N.beta G T.ask.c) * 10 + js.length * 5 + V * 4 := by
      rw [sumL_add, sumL_add, sumL_mul, sumL_mul, sumL_const, vars, tl']
    have c : sumL (trials E L js w.rs) (fun T => T.cuts.length + 1) = sumL (trials E L js w.rs) (fun T => T.cuts.length) + js.length := by rw [sumL_add, sumL_const, tl', Nat.mul_one]
    rw [sumL_add, sumL_const, tl', sumL_congr fun T _ => a T, sumL_add, sumL_mul, sumL_mul, b, c]
  have round : (sumL (trials E L js w.rs) (fun T => offK G L pr (w.N.beta G) T + 4) + 5) ≤ 100 * (P * Z) := by
    rw [offs]
    have a1 := mulb (u := sumL (trials E L js w.rs) (fun T => T.cuts.length) + js.length) (z := 2 * Z) (a := 4 * pr + 4) (k := 8) (p := P) (by omega) (by omega)
    have a2 := mulb (u := sumL (trials E L js w.rs) (fun T => w.N.beta G T.ask.c) * 10 + js.length * 5 + V * 4) (z := 10 * Z) (a := unitK L pr) (k := 4) (p := P) (by omega) (by omega)
    have a3 := mulb (u := js.length) (z := Z) (a := 4) (k := 4) (p := P) (by omega) (by omega)
    have a4 := mulb (u := 1) (z := Z) (a := 5) (k := 5) (p := P) (by omega) (by omega)
    have e1 : 8 * (P * (2 * Z)) = 16 * (P * Z) := by ring
    have e2 : 4 * (P * (10 * Z)) = 40 * (P * Z) := by ring
    omega
  set T := (t + 1) * (L + 1) * (P * Z) with hT
  have T1 : P * Z ≤ T := Nat.le_mul_of_pos_left _ (by positivity)
  have T2 : (t + 1) * (P * Z) ≤ T := by
    have : T = (L + 1) * ((t + 1) * (P * Z)) := by rw [hT]; ring
    rw [this]; exact Nat.le_mul_of_pos_left _ (by omega)
  have c3 : (w.v E G.box G.j L G.dl G.dh fuel).cost ≤ 100 * T := by
    refine s3.trans ((Nat.mul_le_mul (?_ : _ ≤ (t + 1) * (L + 1)) round).trans (le_of_eq (by rw [hT]; ring)))
    have : (t + 1) * (L + 1) = t * L + t + L + 1 := by ring
    omega
  -- the other parts
  have c1 := mulb (u := m) (z := Z) (a := pr + 1) (k := 2) (p := P) (by omega) (by omega)
  have c0 := mulb (u := 1) (z := Z) (a := 30) (k := 30) (p := P) (by omega) (by omega)
  have c2 := mulb (u := js.length) (z := Z) (a := L * (pr + 1) + 3) (k := 5) (p := P) (by omega) (by omega)
  have c2' := mulb (u := R) (z := Z) (a := 8 * pr + 3) (k := 11) (p := P) (by omega) (by omega)
  have c2'' := mulb (u := js.length) (z := Z) (a := 10) (k := 10) (p := P) (by omega) (by omega)
  have fc : sumL w.N.lay (fun Y => (trials E L js w.rs).length + 2 + 2 * pr + (Y.load G w.N.mid + 1) * childK L pr) = m * ((trials E L js w.rs).length + 2 + 2 * pr) + (S + m) * childK L pr := by
    rw [sumL_add, sumL_const, sumL_mul, sumL_add, sumL_const, Nat.mul_one]
  have c4 := mulb (u := S + m) (z := Z) (a := childK L pr) (k := 52) (p := P) (by omega) (by omega)
  have c5 : m * ((trials E L js w.rs).length + 2 + 2 * pr) ≤ 5 * T := by
    have q : (trials E L js w.rs).length + 2 + 2 * pr ≤ 5 * ((t + 1) * P) := by
      have q1 : t + 1 ≤ (t + 1) * P := Nat.le_mul_of_pos_right _ (by omega)
      have q2 : P ≤ (t + 1) * P := Nat.le_mul_of_pos_left _ (by omega)
      have : (trials E L js w.rs).length = js.length := tl
      omega
    refine (mulb (z := Z) (by omega) q).trans ?_
    have : 5 * ((t + 1) * P * Z) = 5 * ((t + 1) * (P * Z)) := by ring
    omega
  have t3' : sumL (js.zip w.rs) (fun q => (trial E L q.1 q.2).cost) ≤ js.length * (L * (pr + 1) + 3) + R * (8 * pr + 3) := t3
  have s6' : (w.r E G.box G.j L G.dl G.dh fuel).cost ≤ 4 * (trials E L js w.rs).length + 5 + sumL w.N.lay (fun Y => (trials E L js w.rs).length + 2 + 2 * pr + (Y.load G w.N.mid + 1) * childK L pr) := s6
  have two' : (w.r E G.box G.j L G.dl G.dh fuel).val.2.length ≤ 2 := two
  have tl' : (trials E L js w.rs).length = js.length := tl
  unfold Wk.own
  rw [fc] at s6'
  rw [← hjs]
  omega

end

end RangeLIS.Curve.High
