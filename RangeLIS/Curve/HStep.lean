import RangeLIS.Curve.HNode

/-!
# Letter H, proofs 15: one step of the bisection is right (H2)

**Paper:** `thm:ordered-maxima`, `sec:halving`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)
open RangeLIS.BelowHalf.Store (Splits)

variable {ι σ : Type} [DecidableEq ι] {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

/-- The question for the site of an accepted offer. -/
def Offer.ask (x : Offer ι σ) : Ask ι := { x.T.ask with lo := x.p, hi := x.p }

section

variable (h : G.Ok t) (hE : E.Good G I F pr) {D miss d : ℕ} (hD : G.Dense D miss) (hd : d ≤ D) {N : Node ι σ} (hN : NodeOk G I d N) (hf : ∀ Y ∈ N.lay, Fuel G L N.mid Y)
include h hE hD hd hN hf

/-- **One step.**  `ts`: the prepared trials, `o`: the candidate of the other terms, `xs`: the sites of the accepted offers. -/
theorem node_step {ts : List (Trial ι σ)} (ht : ∀ T ∈ ts, RoundOk G I L N.mid (N.beta G) T ∧ T.lam = 1)
    (hts : ts.map Trial.toJob = (N.lay.filter fun Y => Y.On G.box (G.j N.mid) (N.s0 G.dl) (N.s1 G.dh)).map (jobOf E G.box N.mid (N.s0 G.dl) (N.s1 G.dh)))
    {o : Option (ℤ × ℤ)} (ho : G.Cand (N.mid, N.s0 G.dl, N.s1 G.dh) o) {fuel : ℕ} (hfu : ts.length * L < fuel) :
    let v := rounds E G.box L (G.j N.mid) (o.map Prod.fst) fuel ts
    ((v.val.2.map fun x => x.T.toJob).Sublist (ts.map Trial.toJob) ∧ (∀ x ∈ v.val.2, x.T.ask.lo ≤ x.p ∧ x.p ≤ x.T.ask.hi) ∧
      v.cost ≤ (ts.length * L + 1) * (sumL ts (fun T => offK G L pr (N.beta G) T + 4) + 5)) ∧
    ∀ xs : List ℤ, List.Forall₂ (fun q x => First q.s0 q.s1 (fun x => G.f q.i x + (G.leg q.c).A x q.lo) x) (v.val.2.map Offer.ask) xs →
      let r := finish E G.box G.j L N N.mid v.val.1 o v.val.2 xs
      StepOk G I D miss d N r.val.1 r.val.2 ∧ r.cost ≤ 4 * ts.length + 5 + sumL N.lay (fun Y => ts.length + 2 + 2 * pr + (Y.load G N.mid + 1) * childK L pr) := by
  have m := Node.mid_rng hN
  obtain ⟨g1, g2, g3⟩ := hN.rng
  set i := N.mid with hi
  have i0 : 0 ≤ i := by omega
  have ib : i < G.b := by omega
  obtain ⟨x, hx⟩ := exists_first h.sites (G.goal i)
  have hx : G.Win i x := hx
  have xw := hN.wins i x m.1 m.2 hx
  have xg := h.given i x i0 ib hx
  have xs0 : N.s0 G.dl ≤ x := max_le xg.1 xw.1
  have xs1 : x ≤ N.s1 G.dh := le_min xg.2 xw.2
  have sd : G.d ≤ N.s0 G.dl := hN.ends.1.trans (le_max_right _ _)
  have se : N.s1 G.dh ≤ G.e := (min_le_right _ _).trans hN.ends.2
  have xO : G.goal i x = G.O i := hx.1.eq
  -- the trials and their layers
  have tr : ∀ T ∈ ts, ∃ Y ∈ N.lay, Y.On G.box (G.j i) (N.s0 G.dl) (N.s1 G.dh) ∧ T.toJob = jobOf E G.box i (N.s0 G.dl) (N.s1 G.dh) Y := fun T hT => by
    have := List.mem_map_of_mem (f := Trial.toJob) hT
    rw [hts] at this
    obtain ⟨Y, y1, y2⟩ := List.mem_map.1 this
    obtain ⟨y3, y4⟩ := List.mem_filter.1 y1
    exact ⟨Y, y3, of_decide_eq_true y4, y2.symm⟩
  have rt : ∀ Y ∈ N.lay, Y.On G.box (G.j i) (N.s0 G.dl) (N.s1 G.dh) → ∃ T ∈ ts, T.toJob = jobOf E G.box i (N.s0 G.dl) (N.s1 G.dh) Y := fun Y hY on => by
    have : jobOf E G.box i (N.s0 G.dl) (N.s1 G.dh) Y ∈ ts.map Trial.toJob := by
      rw [hts]; exact List.mem_map_of_mem (List.mem_filter.2 ⟨hY, decide_eq_true on⟩)
    obtain ⟨T, hT, e⟩ := List.mem_map.1 this
    exact ⟨T, hT, e⟩
  -- a layer with a contact at the winning pair
  have cont : ∀ Y ∈ N.lay, G.In Y.c i x → (∃ p, G.Contact Y.c i x p) → ∃ T ∈ ts, T.toJob = jobOf E G.box i (N.s0 G.dl) (N.s1 G.dh) Y ∧ ∃ p₀, G.First Y.c i x p₀ ∧ T.ask.lo ≤ p₀ ∧ p₀ ≤ T.ask.hi ∧ T.ask.s0 ≤ x ∧ x ≤ T.ask.s1 ∧ Real G T.toJob p₀ = G.O i := by
    intro Y hY hin hc
    have hv := (hN.lay Y hY).vis
    have on : Y.On G.box (G.j i) (N.s0 G.dl) (N.s1 G.dh) := ⟨hin.2.2.1, hin.2.2.2, (max_le xs0 hin.1).trans (le_min xs1 hin.2.1)⟩
    obtain ⟨T, hT, e⟩ := rt Y hY on
    obtain ⟨p, hp⟩ := first_contact h hv hx hc
    have ea : T.ask = Y.box G.box i (N.s0 G.dl) (N.s1 G.dh) := by
      have := congrArg Job.ask e; rwa [jobOf_ask] at this
    have rq := (hN.lay Y hY).req h g1 g3 m.1 m.2 ⟨hin.2.2.1, hin.2.2.2⟩
    obtain ⟨q, hq⟩ := exists_first (hN.lay Y hY).piv (G.K Y.c i)
    have en := (hN.lay Y hY).enclose h g1 g3 m.1 m.2 (m := ⟨i, p, q⟩) ⟨rq, ⟨x, hx, hin, hp⟩, hq⟩ rfl
    have b1 : T.ask.lo ≤ p := by rw [ea]; exact en.1.1
    have b2 : p ≤ T.ask.hi := by rw [ea]; exact en.2.1
    have b3 : T.ask.s0 ≤ x := by rw [ea]; exact max_le xs0 hin.1
    have b4 : x ≤ T.ask.s1 := by rw [ea]; exact le_min xs1 hin.2.1
    exact ⟨T, hT, e, p, hp, b1, b2, b3, b4, real_of_contact h hv hx (ht T hT).1.ok.job (by rw [ea]; rfl) (by rw [ea]; rfl) hp.1 b3 b4 b1 b2⟩
  -- the candidate of the other terms
  have oO : ∀ v, o.map Prod.fst = some v → v ≤ G.O i := fun v e => by
    rcases o with - | ⟨a, y⟩
    · simp at e
    · have e : a = v := by simpa using e
      obtain ⟨⟨o1, o2⟩, o3, -⟩ := ho
      rw [← e, o3]
      exact le_mx (f := G.goal i) (sd.trans o1) (o2.trans se)
  have oth : G.oth x (G.j i) → ∃ y, o = some (G.O i, y) ∧ y ≤ x := fun q => by
    rcases o with - | ⟨a, y⟩
    · exact absurd q (ho x xs0 xs1)
    · obtain ⟨o1, o3, o4⟩ := ho
      obtain ⟨a1, a2⟩ := o4 x xs0 xs1 q
      have := oO a rfl
      have a1 : G.goal i x ≤ a := a1
      have : a = G.O i := by omega
      exact ⟨y, by rw [this], a2 (by show G.goal i x = a; omega)⟩
  obtain ⟨S, S1, S2, S3⟩ := hN.full
  have S2' : ∀ s ∈ (i, x) :: S, 0 ≤ s.1 ∧ s.1 < G.b ∧ G.Win s.1 s.2 := fun s hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨i0, ib, hx⟩
    · exact S2 s hs
  -- a layer with contacts at all solved pairs and here
  have good : ∀ c ∈ G.vis, G.In c i x → (∀ s ∈ (i, x) :: S, G.In c s.1 s.2 → ∃ p, G.Contact c s.1 s.2 p) → ∃ Y ∈ N.lay, Y.c = c ∧ ∃ p, G.Contact Y.c i x p := fun c hc hin H => by
    obtain ⟨p, hp⟩ := H (i, x) List.mem_cons_self hin
    obtain ⟨Y, y1, y2⟩ := S3 i x c m.1 m.2 hx hc hin (hp.1.trans hp.2.1) fun s hs => H s (List.mem_cons_of_mem _ hs)
    exact ⟨Y, y1, y2, p, by rw [y2]; exact hp⟩
  have cover : (∃ y, o = some (G.O i, y) ∧ y ≤ x) ∨ ∃ Y ∈ N.lay, G.In Y.c i x ∧ ∃ p, G.Contact Y.c i x p := by
    rcases hD.covered i x i0 ib hx with q | ⟨c, hc, hin⟩
    · exact Or.inl (oth q)
    · obtain ⟨c', c1, c2, c3⟩ := some_kept h hD hc ((i, x) :: S) (by rw [List.length_cons]; omega) S2'
      have hin' : G.In c' i x := by
        obtain ⟨e1, e2, e3, e4⟩ := h.same c' c1 c hc c2
        unfold Group.In at hin ⊢; rw [e1, e2, e3, e4]; exact hin
      obtain ⟨Y, y1, y2, y3⟩ := good c' c1 hin' c3
      exact Or.inr ⟨Y, y1, by rw [y2]; exact hin', y3⟩
  have lg : sumL ts (fun T => L - Nat.log 2 T.lam) = ts.length * L := by
    rw [← sumL_const]; exact sumL_congr fun T hT => by rw [(ht T hT).2, Nat.log_one_right]; rfl
  obtain ⟨r1, r2, r3, r4, r5⟩ := rounds_spec h hE (β := N.beta G) oO fuel ts (fun T hT => (ht T hT).1) (by
    rcases cover with ⟨y, e, -⟩ | ⟨Y, y1, y2, y3⟩
    · exact Or.inl (by rw [e]; rfl)
    · obtain ⟨T, t1, -, p₀, -, p1, p2, -, -, p3⟩ := cont Y y1 y2 y3
      exact Or.inr ⟨T, t1, p₀, p1, p2, p3⟩) (by rw [lg]; exact hfu)
  rw [lg] at r5
  set V := rounds E G.box L (G.j i) (o.map Prod.fst) fuel ts with hV
  dsimp only
  refine ⟨⟨r2, fun u hu => (r3 u hu).1, r5⟩, fun xs hxs => ?_⟩
  -- the accepted offers with their sites
  have oy : ∀ q : Offer ι σ × ℤ, q ∈ V.val.2.zip xs → ∃ Y ∈ N.lay, q.1.T.toJob = jobOf E G.box i (N.s0 G.dl) (N.s1 G.dh) Y ∧ JobOk G I q.1.T.toJob ∧ q.1.T.ask.c = Y.c ∧ q.1.T.ask.i = i ∧ q.1 ∈ V.val.2 ∧ First q.1.T.ask.s0 q.1.T.ask.s1 (fun x => G.f i x + (G.leg Y.c).A x q.1.p) q.2 := fun q hq => by
    have q1 := (List.of_mem_zip hq).1
    obtain ⟨T, t1, t2⟩ := List.mem_map.1 (r2.subset (List.mem_map_of_mem (f := fun x : Offer ι σ => x.T.toJob) q1))
    obtain ⟨Y, y1, on, y2⟩ := tr T t1
    have e : q.1.T.toJob = jobOf E G.box i (N.s0 G.dl) (N.s1 G.dh) Y := t2.symm.trans y2
    have ea : q.1.T.ask = Y.box G.box i (N.s0 G.dl) (N.s1 G.dh) := by
      have := congrArg Job.ask e; rwa [jobOf_ask] at this
    have z := (List.forall₂_iff_zip.1 ((List.forall₂_map_left_iff).1 hxs)).2 hq
    have c1 : q.1.T.ask.c = Y.c := by rw [ea]; rfl
    have c2 : q.1.T.ask.i = i := by rw [ea]; rfl
    refine ⟨Y, y1, e, by rw [← t2]; exact (ht T t1).1.ok.job, c1, c2, q1, ?_⟩
    have z : First q.1.T.ask.s0 q.1.T.ask.s1 (fun x => G.f q.1.T.ask.i x + (G.leg q.1.T.ask.c).A x q.1.p) q.2 := z
    rwa [c1, c2] at z
  have xl : xs.length = V.val.2.length := by have := hxs.length_eq; rw [List.length_map] at this; exact this.symm
  have vl : V.val.2.length ≤ ts.length := by have := r2.length_le; simpa only [List.length_map] using this
  have all_ge : ∀ q : Offer ι σ × ℤ, q ∈ V.val.2.zip xs → x ≤ q.2 := fun q hq => by
    obtain ⟨Y, y1, y2, y3, y4, y5, y6, y7⟩ := oy q hq
    obtain ⟨p1, p2, -⟩ := r3 q.1 y6
    exact (site_of_real h (hN.lay Y y1).vis hx y3 y4 y5 p1.1 p1.2 p2 y7).1
  -- a contact at the winning pair gives the site and the first contact
  have here : ∀ Y ∈ N.lay, G.In Y.c i x → (∃ p, G.Contact Y.c i x p) → ∃ q ∈ V.val.2.zip xs, q.2 = x ∧ q.1.T.ask.c = Y.c := fun Y y1 y2 y3 => by
    obtain ⟨T, t1, t2, p₀, f0, p1, p2, s1, s2, p3⟩ := cont Y y1 y2 y3
    obtain ⟨u, u1, u2⟩ := r4 T t1 ⟨p₀, p1, p2, p3⟩
    obtain ⟨n, n1, n2⟩ := List.mem_iff_getElem.1 u1
    have nx : n < xs.length := by omega
    have hq : (u, xs[n]) ∈ V.val.2.zip xs := List.mem_iff_getElem.2 ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip, n2]⟩
    obtain ⟨Y', y1', y2', y3', y4', y5', y6', y7'⟩ := oy _ hq
    dsimp only at y2' y3' y4' y5' y6' y7'
    have ec : u.T.ask.c = Y.c := by
      have : u.T.toJob = jobOf E G.box i (N.s0 G.dl) (N.s1 G.dh) Y := u2.trans t2
      have := congrArg Job.ask this; rw [jobOf_ask] at this; rw [this]; rfl
    have ea : u.T.ask = T.ask := congrArg Job.ask u2
    obtain ⟨p4, p5, p6⟩ := r3 u u1
    have y7 : First u.T.ask.s0 u.T.ask.s1 (fun x => G.f i x + (G.leg Y.c).A x u.p) xs[n] := by rw [← ec, y4']; exact y7'
    refine ⟨_, hq, ?_, ec⟩
    exact site_eq h (hN.lay Y y1).vis hx y3' ec y5' p4.1 p4.2 p5 y7 f0.1 (by rw [ea]; exact s1) (by rw [ea]; exact s2) (p6 p₀ (by rw [ea]; exact p1) (by rw [ea]; exact p2) (by rw [u2]; exact p3))
  -- the least site
  obtain ⟨w1, w2⟩ := lowest_spec (v := G.O i) (x := x) (o := o) (xs := xs) (fun y hy => by
      obtain ⟨n, n1, n2⟩ := List.mem_iff_getElem.1 hy
      have := all_ge (V.val.2[n]'(by omega), xs[n]) (List.mem_iff_getElem.2 ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩)
      rw [← n2]; exact this) (fun q e e' => by
      subst e
      obtain ⟨⟨o1, o2⟩, o3, -⟩ := ho
      have : G.goal i q.2 = G.O i := by have o3 : q.1 = G.goal i q.2 := o3; rw [← o3, e']
      exact hx.2 q.2 (best_iff.2 ⟨⟨sd.trans o1, o2.trans se⟩, this⟩)) (by
      rcases cover with ⟨y, e, le⟩ | ⟨Y, y1, y2, y3⟩
      · refine Or.inr ⟨_, e, rfl, le_antisymm le ?_⟩
        subst e
        obtain ⟨⟨o1, o2⟩, o3, -⟩ := ho
        exact hx.2 y (best_iff.2 ⟨⟨sd.trans o1, o2.trans se⟩, (show G.O i = G.goal i y from o3).symm⟩)
      · obtain ⟨q, q1, q2, -⟩ := here Y y1 y2 y3
        exact Or.inl (by rw [← q2]; exact (List.of_mem_zip q1).2))
  -- the reported contacts
  obtain ⟨z1, z2⟩ := zipL_spec V.val.2 xs
  obtain ⟨c1, c2, c3⟩ := report_spec x (V.val.2.zip xs)
  set con := (report x (V.val.2.zip xs)).val with hcon
  have cl : con.length ≤ ts.length := by rw [List.length_zip] at c2; omega
  have cnd : (con.map Prod.fst).Nodup := offers_names hN.nodup (by rw [← hts]; exact r2) x xs
  have cok : ∀ c p, (c, p) ∈ con → c ∈ G.vis ∧ G.In c i x ∧ G.First c i x p := fun c p hp => by
    obtain ⟨q, q1, q2, q3, q4⟩ := (c1 c p).1 hp
    obtain ⟨Y, y1, y2, y3, y4, y5, y6, y7⟩ := oy q q1
    obtain ⟨p1, p2, p3⟩ := r3 q.1 y6
    have hv := (hN.lay Y y1).vis
    rw [q2] at y7
    obtain ⟨-, -, a3, a4⟩ := site_of_real h hv hx y3 y4 y5 p1.1 p1.2 p2 y7
    rw [← q3, y4, ← q4]
    refine ⟨hv, a4, a3, fun p' hp' => ?_⟩
    obtain ⟨T, t1, t2, p₀, f0, b1, b2, s1, s2, b3⟩ := cont Y y1 a4 ⟨p', hp'⟩
    have ea : q.1.T.ask = T.ask := congrArg Job.ask (y2.trans t2.symm)
    exact (p3 p₀ (by rw [ea]; exact b1) (by rw [ea]; exact b2) (by rw [y2, ← t2]; exact b3)).trans (f0.2 p' hp')
  have chas : ∀ Y ∈ N.lay, G.In Y.c i x → (∃ p, G.Contact Y.c i x p) → ∃ p, (Y.c, p) ∈ con := fun Y y1 y2 y3 => by
    obtain ⟨q, q1, q2, q3⟩ := here Y y1 y2 y3
    exact ⟨q.1.p, (c1 _ _).2 ⟨q, q1, q2, q3, rfl⟩⟩
  -- the children
  obtain ⟨p1, p2, ⟨p3, p4⟩, p5, p6, p7, p8⟩ := splits_spec (L := L) h hE g1 g3 m.1 m.2 hx (con := con) N.lay fun Y hY => ⟨hN.lay Y hY, hf Y hY, fun p hp => (cok _ p hp).2.2⟩
  have fin : (finish E G.box G.j L N i V.val.1 o V.val.2 xs).val = (⟨i, G.O i, x, con⟩, if N.lo < i then ⟨N.lo, i, N.xl, x, (splits E G.box G.j L N.lo i N.hi x con N.lay).val.1⟩ :: (if i + 1 < N.hi then [⟨i + 1, N.hi, x, N.xr, (splits E G.box G.j L N.lo i N.hi x con N.lay).val.2⟩] else []) else if i + 1 < N.hi then [⟨i + 1, N.hi, x, N.xr, (splits E G.box G.j L N.lo i N.hi x con N.lay).val.2⟩] else []) := by
    unfold finish
    simp only [val_bind, val_pure, r1, w1, z1, ← hcon]
  have fic : (finish E G.box G.j L N i V.val.1 o V.val.2 xs).cost = (lowest (G.O i) o xs).cost + ((zipL V.val.2 xs).cost + ((report x (V.val.2.zip xs)).cost + (splits E G.box G.j L N.lo i N.hi x con N.lay).cost)) := by
    unfold finish
    simp only [val_bind, cost_bind, val_pure, cost_pure, r1, w1, z1, ← hcon, Nat.add_zero]
  set A := (splits E G.box G.j L N.lo i N.hi x con N.lay).val.1
  set B := (splits E G.box G.j L N.lo i N.hi x con N.lay).val.2
  have fullc : ∀ i' x' c, N.lo ≤ i' → i' < N.hi → G.Win i' x' → c ∈ G.vis → G.In c i' x' → (G.box c).p0 ≤ (G.box c).p1 → (∀ s ∈ (i, x) :: S, G.In c s.1 s.2 → ∃ p, G.Contact c s.1 s.2 p) →
      ∃ Y ∈ N.lay, Y.c = c ∧ (G.In Y.c i x → ∃ p, (Y.c, p) ∈ con) := fun i' x' c a1 a2 a3 a4 a5 a6 a7 => by
    obtain ⟨Y, y1, y2⟩ := S3 i' x' c a1 a2 a3 a4 a5 a6 fun s hs => a7 s (List.mem_cons_of_mem _ hs)
    exact ⟨Y, y1, y2, fun hin => chas Y y1 hin (by rw [y2] at hin ⊢; exact a7 (i, x) List.mem_cons_self hin)⟩
  have left : N.lo < i → NodeOk G I (d + 1) ⟨N.lo, i, N.xl, x, A⟩ := fun k => by
    refine ⟨⟨g1, k, by show i ≤ G.b; omega⟩, ⟨hN.ends.1, by show x ≤ G.e; exact hx.1.1.2⟩, fun i' x' a1 a2 a3 => ?_, fun Y hY => ?_, hN.nodup.sublist p3, (i, x) :: S, by rw [List.length_cons]; omega, S2', fun i' x' c a1 a2 a3 a4 a5 a6 a7 => ?_⟩
    · have a2 : i' < i := a2
      have a1 : N.lo ≤ i' := a1
      exact ⟨(hN.wins i' x' a1 (by omega) a3).1, h.win_mono (by omega) a2.le ib a3 hx⟩
    · obtain ⟨-, -, -, q⟩ := p1 Y hY; exact q
    · have a2 : i' < i := a2
      have a1 : N.lo ≤ i' := a1
      obtain ⟨Y, y1, y2, y3⟩ := fullc i' x' c a1 (by omega) a3 a4 a5 a6 a7
      obtain ⟨Y', y4, y5⟩ := (p7 Y y1 y3).1 i' x' a1 a2 a3 (by rw [y2]; exact a5)
      exact ⟨Y', y4, y5.trans y2⟩
  have right : i + 1 < N.hi → NodeOk G I (d + 1) ⟨i + 1, N.hi, x, N.xr, B⟩ := fun k => by
    refine ⟨⟨by show 0 ≤ i + 1; omega, k, g3⟩, ⟨by show G.d ≤ x; exact hx.1.1.1, hN.ends.2⟩, fun i' x' a1 a2 a3 => ?_, fun Y hY => ?_, hN.nodup.sublist p4, (i, x) :: S, by rw [List.length_cons]; omega, S2', fun i' x' c a1 a2 a3 a4 a5 a6 a7 => ?_⟩
    · have a1 : i + 1 ≤ i' := a1
      have a2 : i' < N.hi := a2
      exact ⟨h.win_mono i0 (by omega) (by omega) hx a3, (hN.wins i' x' (by omega) a2 a3).2⟩
    · obtain ⟨-, -, -, q⟩ := p2 Y hY; exact q
    · have a1 : i + 1 ≤ i' := a1
      have a2 : i' < N.hi := a2
      obtain ⟨Y, y1, y2, y3⟩ := fullc i' x' c (by omega) a2 a3 a4 a5 a6 a7
      obtain ⟨Y', y4, y5⟩ := (p7 Y y1 y3).2 i' x' (by omega) a2 a3 (by rw [y2]; exact a5)
      exact ⟨Y', y4, y5.trans y2⟩
  have mdef : i = (N.lo + N.hi) / 2 := rfl
  rw [fin]
  refine ⟨⟨rfl, ⟨rfl, hx, fun q hq => cok q.1 q.2 hq, fun c hc hin => ?_, cnd⟩, fun K hK => ?_, ?_, fun i' a1 a2 => ?_, ?_, fun c => ?_⟩, ?_⟩
  · -- layers without a report
    have hin : G.In c i x := hin
    have f := few_lost h hD hc ((i, x) :: S) S2'
    refine (List.Sublist.length_le ?_).trans (f.trans (Nat.mul_le_mul_right _ (by rw [List.length_cons]; omega)))
    refine filter_sub ?_
    intro c' hc' q
    simp only [decide_eq_true_eq] at q ⊢
    refine ⟨q.1, fun H => q.2 ?_⟩
    have hin' : G.In c' i x := by
      obtain ⟨e1, e2, e3, e4⟩ := h.same c' hc' c hc q.1
      unfold Group.In at hin ⊢; rw [e1, e2, e3, e4]; exact hin
    obtain ⟨Y, y1, y2, y3⟩ := good c' hc' hin' H
    obtain ⟨p, hp⟩ := chas Y y1 (by rw [y2]; exact hin') y3
    rw [← y2]; exact List.mem_map.2 ⟨_, hp, rfl⟩
  · -- the children are right
    have two : (N.lo < i ∧ K = ⟨N.lo, i, N.xl, x, A⟩) ∨ (i + 1 < N.hi ∧ K = ⟨i + 1, N.hi, x, N.xr, B⟩) := by
      split_ifs at hK with k1 k2 k2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      · exact hK.imp (fun e => ⟨k1, e⟩) fun e => ⟨k2, e⟩
      · exact Or.inl ⟨k1, hK⟩
      · exact Or.inr ⟨k2, hK⟩
    rcases two with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨left k, ⟨le_rfl, by show i ≤ N.hi; omega⟩, ⟨le_rfl, xw.2⟩, fun Y' hY' => ?_, by show 2 * (i - N.lo) ≤ _; omega⟩
      obtain ⟨Y, y1, y2, -⟩ := p1 Y' hY'; exact ⟨Y, y1, y2⟩
    · refine ⟨right k, ⟨by show N.lo ≤ i + 1; omega, le_rfl⟩, ⟨xw.1, le_rfl⟩, fun Y' hY' => ?_, by show 2 * (N.hi - (i + 1)) ≤ _; omega⟩
      obtain ⟨Y, y1, y2, -⟩ := p2 Y' hY'; exact ⟨Y, y1, y2⟩
  · -- their order
    split_ifs with k1 k2 k2
    · refine List.pairwise_cons.2 ⟨fun K hK => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hK
      subst hK
      refine ⟨by show i ≤ i + 1; omega, le_rfl, fun Y hY Y' hY' e => ?_⟩
      obtain ⟨s, s1, s2⟩ := p8 hN.nodup Y hY Y' hY' e
      exact ⟨s, s, s1, s2, le_rfl⟩
    · exact List.pairwise_singleton _ _
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  · -- every request
    by_cases q : i' = i
    · exact Or.inl q
    · right
      rcases lt_or_gt_of_ne q with q | q
      · refine ⟨⟨N.lo, i, N.xl, x, A⟩, ?_, a1, q⟩
        rw [if_pos (by omega)]; exact List.mem_cons_self
      · refine ⟨⟨i + 1, N.hi, x, N.xr, B⟩, ?_, by show i + 1 ≤ i'; omega, a2⟩
        rw [if_pos (by omega : i + 1 < N.hi)]
        split_ifs
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
  · split_ifs <;> simp only [sumL_cons, sumL_nil] <;> omega
  · have q := p5 c
    show sumL _ _ ≤ sumC c (Lay.load G i) N.lay
    split_ifs <;> simp only [sumL_cons, sumL_nil] <;> omega
  · rw [fic]
    have : sumL N.lay (fun Y => con.length + 2 + 2 * pr + (Y.load G i + 1) * childK L pr) ≤ sumL N.lay (fun Y => ts.length + 2 + 2 * pr + (Y.load G i + 1) * childK L pr) := sumL_le fun Y _ => by omega
    rw [List.length_zip] at c3
    omega

end

end RangeLIS.Curve.High
