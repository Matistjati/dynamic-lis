import RangeLIS.Curve.ACost

/-!
# D6 for the logs: the price of the birth, of an event, and of the new logs (`start_cost`, `event_cost`, `put_cost`)

**Paper:** `lem:setup`.

"The completed quota pays (11) and (34) for the ending and replacing structures": a closing with `h` records in its span costs `≲ S + h`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (lg)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

theorem clog_dom {b : Box} (w : b.Within (tri fx.I.d fx.I.e)) : Nat.clog 2 (b.c₂ - b.r₁ + 1).toNat ≤ Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat := Nat.clog_mono_right _ (by unfold Box.Within tri at w; dsimp only at w; omega)

/-- **One closing.** -/
theorem shut_cost (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : Qs ≤ S) {Λ : ℕ} (rt : Rate n fx Λ) {G : Array GenLog} {x : Shut} {r : GenLog} (hr : G[x.i]? = some r) (M : Mid n S Qs K fx Q v m x.i r)
    (sh : ShutOk S (recOf Q v (m + 1)) G (v m).2.c.2 x) : let h := held (recOf Q v (m + 1)) x.g.dom
    shutCost fx.b (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) G x + endCost fx.I.b x.pts r + (x.plans.length + 2) + 1 ≤ 30 * Λ ^ 3 * (S + h) ∧ (x.plans.map fun P => S + P.p).sum ≤ 3 * Λ * (S + h) := by
  obtain ⟨r', r1, r2, r3, r4⟩ := sh.gen
  rw [hr] at r1; obtain rfl := Option.some.inj r1
  intro h
  have pr := M.log.dom.1
  have de : r.g.dom.r₁ ≤ r.g.dom.c₂ := by have := pr.1; have := pr.2; omega
  have lb := L.labels
  have df : r.g.dom.c₂ - r.g.dom.r₁ ≤ n := by have := M.log.dom.2; unfold Box.Within tri at this; dsimp only at this; omega
  have hr2 : h = held (recOf Q v (m + 1)) r.g.dom := by rw [← r2]
  obtain ⟨l1, l2⟩ := M.alive.list L hm
  have hb : held (recOf Q v r.g.birth) r.g.dom ≤ h := by rw [hr2]; exact held_mono (rec_mono M.log.birth) _
  -- the count
  have seen : r.seen ≤ S + h := by
    have q := M.log.quota
    have a : r.seen ≤ r.quota := by
      have a1 := M.alive.seen
      rw [cnt_succ _ _ M.born] at a1
      have := M.before
      split_ifs at a1 <;> omega
    split_ifs at q
    · omega
    · have := Nat.div_le_self (held (recOf Q v r.g.birth) r.g.dom) S; omega
  obtain ⟨p1, p2⟩ := renew_sum (c := x.g.dom) (X := x.plans) (R := recOf Q v (m + 1)) hS.1 (by rw [r2]; exact de) sh.parts (fun P hP => ⟨(sh.rule P hP).p, (sh.rule P hP).large⟩) (Λ := Λ)
    ((Nat.succ_le_succ (by rw [r2]; exact clog_dom M.log.dom.2)).trans rt.levels)
  have p1 : x.plans.length ≤ 1 + 2 * Λ * h := p1
  have p2 : (x.plans.map fun P => S + P.p).sum ≤ S + 3 * Λ * h := p2
  have h8 := rt.eight
  refine ⟨?_, p2.trans ?_⟩
  swap
  · rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
  have pl : x.pts.length ≤ h := by rw [r3, l1, hr2]; exact L.few hm _
  have pb : (ptsOf r.g.dom (Q r.g.birth)).length ≤ h := (L.few (M.log.birth.trans hm) _).trans hb
  have ln : ∀ u ≤ N, (ptsOf r.g.dom (Q u)).length ≤ n := fun u hu => (List.length_filter_le _ _).trans (L.pts u hu).2
  have s1 := L.span hm r.g.dom
  have s0 := L.span (M.log.birth.trans hm) r.g.dom
  have ep : x.pts = ptsOf r.g.dom (Q (m + 1)) := by rw [r3, l1]
  have c1 : (triangleT x.pts fx.I.b r.g.dom.r₁ r.g.dom.c₂).cost ≤ Λ * (h + 1) := by
    have := (triangleGood.2 n x.pts fx.I.a fx.I.b r.g.dom.r₁ r.g.dom.c₂ (by rw [ep]; exact s1) L.slab.1 de df (by rw [ep]; exact ln _ hm)).2.2.2.2
    exact this.trans (Nat.mul_le_mul rt.tri (by omega))
  have c2 : (changeT r.g.dom.r₁ r.g.dom.c₂ (triangleT x.pts fx.I.b r.g.dom.r₁ r.g.dom.c₂).val.2 r.base).cost ≤ Λ * (2 * h + 1) := by
    have := (changeGood.2 n _ x.pts fx.I.a fx.I.b r.g.dom.r₁ r.g.dom.c₂ s0 (by rw [ep]; exact s1) L.slab.1 de df (ln _ (M.log.birth.trans hm)) (by rw [ep]; exact ln _ hm)).2
    rw [← M.log.base] at this
    exact this.trans (Nat.mul_le_mul rt.change (by omega))
  have c3 : (r.shelf.list).cost ≤ 4 * Λ * (S + 2 * h) + 1 := l2.trans (Nat.add_le_add_right (Nat.mul_le_mul (by have := rt.log; omega) (by omega)) 1)
  have c4 : (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) * ((2 * fx.b + 8) * x.plans.length + 3 * x.pts.length) ≤ Λ * (3 * Λ * (1 + 2 * Λ * h) + 3 * h) :=
    Nat.mul_le_mul rt.levels (Nat.add_le_add (Nat.mul_le_mul (by have := rt.b; omega) p1) (Nat.mul_le_mul_left _ pl))
  have ex : shutCost fx.b (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) G x = (r.shelf.list).cost + (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) * ((2 * fx.b + 8) * x.plans.length + 3 * x.pts.length) + 3 := by
    unfold shutCost; rw [hr]; rfl
  rw [ex]
  unfold endCost
  have S1 := hS.1
  set T := Λ ^ 3 * (S + h) with hT
  have q2 : Λ ^ 2 * (S + h) ≤ T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q1 : Λ * (S + h) ≤ Λ ^ 2 * (S + h) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have q0 : 8 * (S + h) ≤ Λ * (S + h) := Nat.mul_le_mul_right _ h8
  have r1 : Λ * (h + 1) ≤ Λ * (S + h) := Nat.mul_le_mul_left _ (by omega)
  have r2 : Λ * (2 * h + 1) ≤ 2 * (Λ * (S + h)) := by
    calc _ ≤ Λ * (2 * (S + h)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have r3 : 4 * Λ * (S + 2 * h) ≤ 8 * (Λ * (S + h)) := by
    calc _ ≤ 4 * Λ * (2 * (S + h)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have r4 : Λ * (3 * Λ * (1 + 2 * Λ * h) + 3 * h) ≤ 3 * (Λ ^ 2 * (S + h)) + 6 * T + 3 * (Λ * (S + h)) := by
    have a1 : Λ ^ 2 * 1 ≤ Λ ^ 2 * (S + h) := Nat.mul_le_mul_left _ (by omega)
    have a2 : Λ ^ 3 * h ≤ T := Nat.mul_le_mul_left _ (by omega)
    have a3 : Λ * h ≤ Λ * (S + h) := Nat.mul_le_mul_left _ (by omega)
    have e : Λ * (3 * Λ * (1 + 2 * Λ * h) + 3 * h) = 3 * (Λ ^ 2 * 1) + 6 * (Λ ^ 3 * h) + 3 * (Λ * h) := by ring
    omega
  have r5 : 2 * Λ * h ≤ 2 * (Λ * (S + h)) := by
    have : Λ * h ≤ Λ * (S + h) := Nat.mul_le_mul_left _ (by omega)
    have e : 2 * Λ * h = 2 * (Λ * h) := by ring
    omega
  have e30 : 30 * Λ ^ 3 * (S + h) = 30 * T := by rw [hT]; ring
  omega

theorem sum_le_sum_map {α : Type} {f g : α → ℕ} {L : List α} (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := List.sum_le_sum h

theorem sum_flat {α β : Type} (f : α → List β) (g : β → ℕ) : ∀ L : List α, ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flat f g L, List.map_cons, List.sum_cons]

/-- **An event**, and the records of the new logs after it. -/
theorem event_cost (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : Qs ≤ S) {Λ : ℕ} (rt : Rate n fx Λ) : let o := eventT fx (v m).1 (v m).2 st; let Y := (o.val.2.2.map fun x => S + held (recOf Q v (m + 1)) x.1.dom).sum
    o.cost ≤ 5 * Λ ^ 3 + 30 * Λ ^ 3 * Y ∧ (o.val.1.wait.map fun P => S + P.p).sum ≤ 3 * Λ * Y := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := mid_see L hm I
  obtain ⟨u1, u2, _, t⟩ := mid_turn L hm I hS.2
  obtain ⟨ev, ec⟩ := event_val I
  have F := (I.fits m le_rfl).1
  have pc := (Dyad.path_spec (y := (v m).2.c.2) F).2
  have ran := (I.fits m le_rfl).2.2
  dsimp only
  rw [ev, ec]
  set z := (v m).2.c
  set P := ((st.tree m).pathT z.2 fx.I.d fx.I.e).val
  set G := (seeT z (v m).2.ins P st.gens).val
  set R := (st.recs.addT fx.b 0 z.2).val
  set tt := (turnT fx.N.S fx.b R G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size)
  have shV : ∀ x ∈ tt.val.2.1, x.i ∈ (st.tree m).list := fun x hx => t.moved.shut_mem (List.mem_map_of_mem hx)
  have endC := (end_spec fx.I.b (m + 1) tt.val.2.1 G (t.moved.order.nodup ((I.fits m le_rfl).2.1.filter _)) fun x hx => by rw [show G.size = _ from s1]; exact ran _ (shV x hx)).2.2.2
  have lp : P.length ≤ Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat := by
    have c := F.parts.path z.2
    rw [List.countP_map, List.countP_eq_length_filter] at c
    rw [show P = _ from s0]; exact c
  have lc : (st.tree m).list.countP (fun i => decide ((genOf G i).dom.Sees z.2)) = P.length := by
    rw [show P = _ from s0, List.countP_eq_length_filter]
    congr 1; exact List.filter_congr fun i _ => by rw [show genOf G i = _ from s3 i]
  have tc := t.cost
  rw [lc] at tc
  have cl : ∀ x ∈ tt.val.2.1, shutCost fx.b (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) G x + ((G[x.i]?).map (endCost fx.I.b x.pts)).getD 0 + (x.plans.length + 2) + 1 ≤ 30 * Λ ^ 3 * (S + held (recOf Q v (m + 1)) x.g.dom) ∧
      (x.plans.map fun P => S + P.p).sum ≤ 3 * Λ * (S + held (recOf Q v (m + 1)) x.g.dom) := by
    intro x hx
    obtain ⟨r, e, M⟩ := s4 x.i (shV x hx)
    have e' : G[x.i]? = some r := e
    have := shut_cost L hm I hS hQ rt e' M (t.moved.shut x hx)
    rw [e']; exact this
  have big : (tt.val.2.1.map (shutCost fx.b (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) G)).sum + (tt.val.2.1.map fun x => ((G[x.i]?).map (endCost fx.I.b x.pts)).getD 0).sum + (tt.val.2.1.map fun x => x.plans.length + 2).sum + tt.val.2.1.length ≤
      30 * Λ ^ 3 * (tt.val.2.1.map fun x => S + held (recOf Q v (m + 1)) x.g.dom).sum := by
    have a := sum_le_sum_map fun x hx => (cl x hx).1
    rw [List.sum_map_mul_left] at a
    refine le_trans (le_of_eq ?_) a
    generalize tt.val.2.1 = X
    clear a cl tc endC shV ev ec t
    induction X with
    | nil => rfl
    | cons x X ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ← ih]; ring
  have eY : ((tt.val.2.1.map fun x : Shut => (x.g, x.plans)).map fun x => S + held (recOf Q v (m + 1)) x.1.dom).sum = (tt.val.2.1.map fun x => S + held (recOf Q v (m + 1)) x.g.dom).sum := by rw [List.map_map]; rfl
  refine ⟨?_, ?_⟩
  · rw [eY]
    have h8 := rt.eight
    have hE := rt.levels
    have lp' : P.length ≤ Λ := by omega
    have s6 : (lg n + 4) * P.length ≤ 2 * Λ * Λ := Nat.mul_le_mul (by have := rt.log; omega) lp'
    have e2 : 2 * Λ * Λ = 2 * Λ ^ 2 := by ring
    have h2 : 8 * Λ ≤ Λ ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h8
    have h3 : 8 * Λ ^ 2 ≤ Λ ^ 3 := by rw [pow_succ Λ 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ h8
    have hb := rt.b
    rw [endC]
    have s5' : (seeT z (v m).2.ins P st.gens).cost ≤ (lg n + 4) * P.length + 1 := s5
    have pc' : ((st.tree m).pathT z.2 fx.I.d fx.I.e).cost ≤ P.length + 1 := pc
    have u2' : (st.recs.addT fx.b 0 z.2).cost = fx.b + 1 := u2
    omega
  · rw [eY]
    show ((newOf tt.val.2.1).map fun P => S + P.p).sum ≤ _
    unfold newOf
    rw [sum_flat, ← List.sum_map_mul_left]
    exact sum_le_sum_map fun x hx => (cl x hx).2

/-- **The new logs.** -/
theorem put_cost (L : Live n N fx Q v) (hm : m ≤ N) {Λ : ℕ} (r : Rate n fx Λ) (hS : 1 ≤ S) (hK : 1 ≤ K) {o : LogSt} (ho : o.fx = fx) (F : ∀ P ∈ o.wait, Fresh S fx Q v m P) {E : List Gen}
    (hE : List.Forall₂ (fun P g => g.dom = P.dom ∧ g.terms.length * S ≤ K * (S + P.p)) o.wait E) : (putT E o).cost ≤ 40 * (Λ * K) * (o.wait.map fun P => S + P.p).sum + 1 := by
  have := enters_cost (Qs := o.Qs) L hm r hS hK F hE o.gens
  rw [← ho] at this
  exact this

/-- **The birth.** -/
theorem start_cost (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) {Λ : ℕ} (rt : Rate n fx Λ) :
    (startT fx (Q 0)).cost ≤ 20 * Λ ^ 3 * ((Q 0).length + S) ∧ ((startT fx (Q 0)).val.1.wait.map fun P => S + P.p).sum ≤ 3 * Λ * ((Q 0).length + S) := by
  obtain ⟨a, p, e, c⟩ := start_spec L hS.2
  have h8 := rt.eight
  have hr : held (recOf Q v 0) (tri fx.I.d fx.I.e) ≤ (Q 0).length := by
    refine (held_le_card _ _).trans ?_
    unfold recOf
    simp only [List.range_zero, List.map_nil, List.toFinset_nil, Finset.union_empty]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  rw [e]
  set o := plansT S fx.b (Count.fillT fx.b (Q 0) .nil).val ((fx.I.e - fx.I.d).toNat + 1) fx.I.d fx.I.e (Q 0) 0
  obtain ⟨p1, p2⟩ := parts_sum (Λ := Λ) hS.1 p.parts (fun P hP => ⟨(p.rule P hP).p, (p.rule P hP).large⟩) rt.levels
  set x := (Q 0).length
  have p1' : o.val.1.length ≤ 1 + 2 * Λ * x := p1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) 1)
  have p2' : (o.val.1.map fun P => S + P.p).sum ≤ S + 3 * Λ * x := p2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) S)
  constructor
  · refine c.trans ?_
    have c1 : (fx.b + 2) * x ≤ 2 * Λ * x := Nat.mul_le_mul_right _ (by have := rt.b; omega)
    have c2 : (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) * ((2 * fx.b + 8) * o.val.1.length + 3 * x) ≤ Λ * (3 * Λ * (1 + 2 * Λ * x) + 3 * x) :=
      Nat.mul_le_mul rt.levels (Nat.add_le_add (Nat.mul_le_mul (by have := rt.b; omega) p1') le_rfl)
    have e1 : Λ * (3 * Λ * (1 + 2 * Λ * x) + 3 * x) = 3 * (Λ ^ 2 * 1) + 6 * (Λ ^ 3 * x) + 3 * (Λ * x) := by ring
    have S1 := hS.1
    set T := Λ ^ 3 * (x + S) with hT
    have q2 : Λ ^ 2 * (x + S) ≤ T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have q1 : Λ * (x + S) ≤ Λ ^ 2 * (x + S) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    have q0 : 8 * (x + S) ≤ Λ * (x + S) := Nat.mul_le_mul_right _ h8
    have r1 : Λ ^ 2 * 1 ≤ Λ ^ 2 * (x + S) := Nat.mul_le_mul_left _ (by omega)
    have r2 : Λ ^ 3 * x ≤ T := Nat.mul_le_mul_left _ (by omega)
    have r3 : Λ * x ≤ Λ * (x + S) := Nat.mul_le_mul_left _ (by omega)
    have r4 : 2 * Λ * x = 2 * (Λ * x) := by ring
    have e20 : 20 * Λ ^ 3 * (x + S) = 20 * T := by rw [hT]; ring
    omega
  · refine p2'.trans ?_
    rw [Nat.mul_add, Nat.add_comm]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _

end RangeLIS.Curve.Ind.Logs
