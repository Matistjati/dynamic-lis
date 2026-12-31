import RangeLIS.Curve.HJobs

/-!
# Letter H, proofs 12: the rounds of one request (H4, "Double `λ` on each provisional offer tying the largest value")

**Paper:** `thm:ordered-maxima`, `lem:star`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι σ α : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

theorem sumL_lt {l : List α} {f g : α → ℕ} (h : ∀ x ∈ l, f x ≤ g x) (h' : ∃ x ∈ l, f x < g x) : sumL l f < sumL l g := by
  induction l with
  | nil => obtain ⟨x, hx, -⟩ := h'; simp at hx
  | cons a l ih =>
    rw [sumL_cons, sumL_cons]
    have h1 := h a List.mem_cons_self
    have h2 := sumL_le fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨x, hx, q⟩ := h'
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨x, hx, q⟩; omega

theorem topL_spec (v : α → ℤ) : ∀ (l : List α) (o : Option ℤ), (∀ x, o = some x → ∃ m, (topL v l o).val = some m ∧ x ≤ m) ∧ (∀ a ∈ l, ∃ m, (topL v l o).val = some m ∧ v a ≤ m) ∧
    (∀ m, (topL v l o).val = some m → o = some m ∨ ∃ a ∈ l, v a = m) ∧ (topL v l o).cost = l.length + 1
  | [], o => ⟨fun x h => ⟨x, h, le_rfl⟩, fun a h => by simp at h, fun m h => Or.inl h, rfl⟩
  | a :: l, o => by
    obtain ⟨h1, h2, h3, h4⟩ := topL_spec v l (some (o.elim (v a) (max (v a))))
    have e : topL v (a :: l) o = (do tick; topL v l (some (o.elim (v a) (max (v a))))) := rfl
    rw [e]
    simp only [val_bind, cost_bind, cost_tick, List.length_cons]
    obtain ⟨m, m1, m2⟩ := h1 _ rfl
    refine ⟨fun x hx => ⟨m, m1, ?_⟩, fun b hb => ?_, fun m' hm => ?_, by omega⟩
    · rw [hx, Option.elim_some] at m2; exact (le_max_right _ _).trans m2
    · rcases List.mem_cons.1 hb with rfl | hb
      · refine ⟨m, m1, ?_⟩
        rcases o with - | x
        · exact m2
        · exact (le_max_left _ _).trans m2
      · exact h2 b hb
    · rcases h3 m' hm with q | ⟨b, hb, q⟩
      · rcases o with - | x
        · exact Or.inr ⟨a, List.mem_cons_self, by simpa using q⟩
        · simp only [Option.elim_some, Option.some.injEq] at q
          rcases max_choice (v a) x with r | r
          · exact Or.inr ⟨a, List.mem_cons_self, by rw [← q, r]⟩
          · exact Or.inl (by rw [← q, r])
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, q⟩

/-- What is known of a trial in the rounds of the request `i`; `β`: the bound (3) by layers. -/
structure RoundOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (L : ℕ) (i : ℤ) (β : ι → ℕ) (T : Trial ι σ) : Prop where
  ok : TrialOk G I T
  nm : T.ask.i = i
  size : (G.box T.ask.c).p1 - (G.box T.ask.c).p0 + 2 ≤ 2 ^ L
  pos : 1 ≤ T.lam
  lam : T.lam ≤ 2 * β T.ask.c + 1
  big : 2 * β T.ask.c + 2 ≤ 2 ^ L
  bound : ∀ lam p : ℤ, (G.box T.ask.c).p0 ≤ p → p ≤ (G.box T.ask.c).p1 → (T.k = T.ask.i ∨ T.ask.lo ≤ p ∧ p ≤ T.ask.hi) → G.O i + lam ≤ G.W T.ask.c T.k p + (G.leg T.ask.c).C0 p (G.j i) + T.m → lam ≤ β T.ask.c

/-- The price of one offer. -/
def offK (G : Group ι) (L pr : ℕ) (β : ι → ℕ) (T : Trial ι σ) : ℕ := (T.cuts.length + 1) * (4 * pr + 4) + (5 * (2 * β T.ask.c + 1) + 4 * vary (Known G T.toJob) T.ask.lo T.ask.hi) * unitK L pr

theorem real_le (h : G.Ok t) {J : Job ι σ} (hJ : JobOk G I J) {p : ℤ} (p1 : J.ask.lo ≤ p) (p2 : p ≤ J.ask.hi) : Real G J p ≤ G.O J.ask.i := by
  have a := h.le_O hJ.vis hJ.req (hJ.pivots.1.trans p1) (p2.trans hJ.pivots.2.2)
  have b : G.B J.ask.c J.ask.i J.ask.s0 J.ask.s1 p ≤ G.V J.ask.c J.ask.i p := mx_sub hJ.sites.1 hJ.sites.2.2 hJ.sites.2.1
  unfold Group.K Group.g at a
  unfold Real; omega

/-- The next `λ` of a trial. -/
def next (E : Reads ι σ) (bx : ι → LayerBox) (L : ℕ) (j : ℤ) (v : Option ℤ) (T : Trial ι σ) : Trial ι σ :=
  if some (offer E bx L j T).val.val = v ∧ ¬(offer E bx L j T).val.pass then { T with lam := 2 * T.lam } else T

theorem next_job (bx : ι → LayerBox) (j : ℤ) (v : Option ℤ) (T : Trial ι σ) : (next E bx L j v T).toJob = T.toJob ∧ (next E bx L j v T).cuts = T.cuts := by unfold next; split_ifs <;> exact ⟨rfl, rfl⟩

/-- **The rounds.**  The value is the target `O_i`; the accepted offers are actual scores with this value, one for each trial that can attain it. -/
theorem rounds_spec (h : G.Ok t) (hE : E.Good G I F pr) {i : ℤ} {β : ι → ℕ} {o : Option ℤ} (ho : ∀ v, o = some v → v ≤ G.O i) : ∀ (n : ℕ) (ts : List (Trial ι σ)), (∀ T ∈ ts, RoundOk G I L i β T) →
    (o = some (G.O i) ∨ ∃ T ∈ ts, ∃ p, T.ask.lo ≤ p ∧ p ≤ T.ask.hi ∧ Real G T.toJob p = G.O i) → sumL ts (fun T => L - Nat.log 2 T.lam) < n →
    let r := rounds E G.box L (G.j i) o n ts
    r.val.1 = G.O i ∧ (r.val.2.map fun x => x.T.toJob).Sublist (ts.map Trial.toJob) ∧
    (∀ x ∈ r.val.2, (x.T.ask.lo ≤ x.p ∧ x.p ≤ x.T.ask.hi) ∧ Real G x.T.toJob x.p = G.O i ∧ ∀ p, x.T.ask.lo ≤ p → p ≤ x.T.ask.hi → Real G x.T.toJob p = G.O i → x.p ≤ p) ∧
    (∀ T ∈ ts, (∃ p, T.ask.lo ≤ p ∧ p ≤ T.ask.hi ∧ Real G T.toJob p = G.O i) → ∃ x ∈ r.val.2, x.T.toJob = T.toJob) ∧
    r.cost ≤ (sumL ts (fun T => L - Nat.log 2 T.lam) + 1) * (sumL ts (fun T => offK G L pr β T + 4) + 5)
  | 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, ts, H, cov, hn => by
    set j := G.j i with hj
    -- one offer
    have off : ∀ T ∈ ts, (offer E G.box L j T).val.T = T ∧ (∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → Real G T.toJob p ≤ (offer E G.box L j T).val.val) ∧
        ((offer E G.box L j T).val.pass = true → (T.ask.lo ≤ (offer E G.box L j T).val.p ∧ (offer E G.box L j T).val.p ≤ T.ask.hi) ∧ (offer E G.box L j T).val.val = Real G T.toJob (offer E G.box L j T).val.p ∧
          ∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → Real G T.toJob p = (offer E G.box L j T).val.val → (offer E G.box L j T).val.p ≤ p) ∧
        ((offer E G.box L j T).val.pass = false → G.O i ≤ (offer E G.box L j T).val.val → T.lam ≤ β T.ask.c) ∧ (offer E G.box L j T).cost ≤ offK G L pr β T := fun T hT => by
      have R := H T hT
      have := offer_spec h hE R.ok R.size
      rw [R.nm, ← hj] at this
      obtain ⟨a1, a2, a3, a4, a5⟩ := this
      refine ⟨a1, a2, a3, fun f g => ?_, a5.trans ?_⟩
      · obtain ⟨p, p1, p2, p3, p4⟩ := a4 f
        have := R.bound T.lam p p1 p2 (by rw [R.nm]; exact p3) (by rw [p4] at g; rw [← hj]; omega)
        omega
      · have := R.lam
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    set os := ts.map fun T => (offer E G.box L j T).val with hos
    set v := (topL Offer.val os o).val with hv
    obtain ⟨v1, v2, v3, v4⟩ := topL_spec Offer.val os o
    have ge : ∃ m, v = some m ∧ G.O i ≤ m := by
      rcases cov with c | ⟨T, hT, p, p1, p2, p3⟩
      · exact v1 _ c
      · obtain ⟨m, m1, m2⟩ := v2 _ (List.mem_map_of_mem hT)
        exact ⟨m, m1, by rw [← p3]; exact ((off T hT).2.1 p p1 p2).trans m2⟩
    obtain ⟨m, hm, mO⟩ := ge
    have oc : (os.map fun x => x.T.toJob) = ts.map Trial.toJob := by
      rw [hos, List.map_map]
      exact List.map_congr_left fun T hT => by show (offer E G.box L j T).val.T.toJob = _; rw [(off T hT).1]
    have cost1 : (traverseL (offer E G.box L j) ts).cost ≤ sumL ts (offK G L pr β) + ts.length + 1 := by
      rw [cost_traverseL]
      have : sumL ts (fun T => (offer E G.box L j T).cost) ≤ sumL ts (offK G L pr β) := sumL_le fun T hT => (off T hT).2.2.2.2
      exact Nat.add_le_add_right (Nat.add_le_add_right this _) _
    have ol : os.length = ts.length := by rw [hos, List.length_map]
    have ks : sumL ts (fun T => offK G L pr β T + 4) = sumL ts (offK G L pr β) + ts.length * 4 := by rw [sumL_add, sumL_const]
    have eq : rounds E G.box L j o (n + 1) ts = (do
        tick
        let os ← traverseL (offer E G.box L j) ts
        let v ← topL Offer.val os o
        let bad ← filterL (fun x => some x.val = v ∧ ¬x.pass) os
        if bad.isEmpty then do
          let ok ← filterL (fun x => some x.val = v) os
          return (v.getD 0, ok)
        else do
          let ts ← mapL (fun x => if some x.val = v ∧ ¬x.pass then { x.T with lam := 2 * x.T.lam } else x.T) os
          rounds E G.box L j o n ts) := rfl
    dsimp only
    rw [eq]
    simp only [val_bind, cost_bind, val_ite, cost_ite]
    split_ifs with bad
    · simp only [val_bind, cost_bind, cost_tick, val_traverseL, val_filterL, cost_filterL, val_pure, cost_pure, val_mapL, cost_mapL, ← hos, ← hv, v4, ol] at bad ⊢
      have pass : ∀ x ∈ os, some x.val = v → x.pass = true := fun x hx e => by
        by_contra k
        have := List.isEmpty_iff.1 bad
        rw [List.filter_eq_nil_iff] at this
        exact this x hx (by simp [e, k])
      have mm : m = G.O i := by
        refine le_antisymm ?_ mO
        rcases v3 m hm with q | ⟨x, hx, q⟩
        · exact ho m q
        · have ps := pass x hx (by rw [q, hm])
          obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
          obtain ⟨c1, c2, -⟩ := (off T hT).2.2.1 ps
          rw [← q, c2, ← (H T hT).nm]
          exact real_le h (H T hT).ok.job c1.1 c1.2
      refine ⟨by rw [hm]; exact mm, ?_, fun x hx => ?_, fun T hT q => ?_, ?_⟩
      · rw [← oc]; exact List.filter_sublist.map _
      · obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
        have x2 : some x.val = v := by simpa using x2
        have ps := pass x x1 x2
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 x1
        obtain ⟨c1, c2, c3⟩ := (off T hT).2.2.1 ps
        have e : (offer E G.box L j T).val.val = G.O i := by rw [hm, Option.some.injEq] at x2; rw [x2, mm]
        rw [(off T hT).1]
        exact ⟨c1, by rw [← c2, e], fun p p1 p2 p3 => c3 p p1 p2 (by rw [p3, e])⟩
      · obtain ⟨p, p1, p2, p3⟩ := q
        refine ⟨_, List.mem_filter.2 ⟨List.mem_map_of_mem hT, ?_⟩, by rw [(off T hT).1]⟩
        obtain ⟨m', e1, e2⟩ := v2 _ (List.mem_map_of_mem hT)
        have : m' = m := by have := e1.symm.trans hm; simpa using this
        have := (off T hT).2.1 p p1 p2
        have : (offer E G.box L j T).val.val = m := by omega
        simp only [this, hm, decide_true]
      · rw [ks, Nat.succ_mul]; omega
    · simp only [val_bind, cost_bind, cost_tick, val_traverseL, val_filterL, cost_filterL, val_pure, cost_pure, val_mapL, cost_mapL, ← hos, ← hv, v4, ol] at bad ⊢
      have nx : (os.map fun x => if some x.val = v ∧ ¬x.pass then { x.T with lam := 2 * x.T.lam } else x.T) = ts.map (next E G.box L j v) := by
        rw [hos, List.map_map]
        refine List.map_congr_left fun T hT => ?_
        show (if some (offer E G.box L j T).val.val = v ∧ ¬(offer E G.box L j T).val.pass then _ else _) = _
        rw [(off T hT).1]; rfl
      rw [nx]
      have fail : ∀ T ∈ ts, some (offer E G.box L j T).val.val = v ∧ ¬(offer E G.box L j T).val.pass → T.lam ≤ β T.ask.c := fun T hT q => by
        refine (off T hT).2.2.2.1 (by simpa using q.2) ?_
        have := q.1; rw [hm, Option.some.injEq] at this; omega
      have lg : ∀ T ∈ ts, L - Nat.log 2 (next E G.box L j v T).lam ≤ L - Nat.log 2 T.lam ∧ ((some (offer E G.box L j T).val.val = v ∧ ¬(offer E G.box L j T).val.pass) → L - Nat.log 2 (next E G.box L j v T).lam < L - Nat.log 2 T.lam) := fun T hT => by
        have R := H T hT
        by_cases q : some (offer E G.box L j T).val.val = v ∧ ¬(offer E G.box L j T).val.pass
        · have e : (next E G.box L j v T).lam = T.lam * 2 := by unfold next; rw [if_pos q, Nat.mul_comm]
          have lb := fail T hT q
          have l1 : Nat.log 2 (T.lam * 2) = Nat.log 2 T.lam + 1 := Nat.log_mul_base (by norm_num) (by have := R.pos; omega)
          have l2 : Nat.log 2 (T.lam * 2) ≤ L := by
            refine (Nat.log_mono_right (b := 2) (by have := R.big; omega : T.lam * 2 ≤ 2 ^ L)).trans ?_
            rw [Nat.log_pow (by norm_num)]
          rw [e, l1]; omega
        · have e : (next E G.box L j v T).lam = T.lam := by unfold next; rw [if_neg q]
          rw [e]; exact ⟨le_rfl, fun k => absurd k q⟩
      have ms : sumL (ts.map (next E G.box L j v)) (fun T => L - Nat.log 2 T.lam) < sumL ts (fun T => L - Nat.log 2 T.lam) := by
        rw [sumL_map]
        refine sumL_lt (fun T hT => (lg T hT).1) ?_
        have : (os.filter fun x => decide (some x.val = v ∧ ¬x.pass)) ≠ [] := fun e => bad (by rw [e]; rfl)
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ this
        obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 x1
        exact ⟨T, hT, (lg T hT).2 (of_decide_eq_true x2)⟩
      have jb : (ts.map (next E G.box L j v)).map Trial.toJob = ts.map Trial.toJob := by
        rw [List.map_map]; exact List.map_congr_left fun T _ => (next_job G.box j v T).1
      have ks' : sumL (ts.map (next E G.box L j v)) (fun T => offK G L pr β T + 4) = sumL ts (fun T => offK G L pr β T + 4) := by
        rw [sumL_map]
        refine sumL_congr fun T _ => ?_
        obtain ⟨e1, e2⟩ := next_job (E := E) (L := L) G.box j v T
        unfold offK; rw [e1, e2]
      obtain ⟨b1, b2, b3, b4, b5⟩ := rounds_spec h hE ho n (ts.map (next E G.box L j v)) (fun T' hT' => by
          obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
          have R := H T hT
          unfold next
          split_ifs with q
          · have := fail T hT q
            have := R.pos
            exact ⟨R.ok.lam _, R.nm, R.size, by show 1 ≤ 2 * T.lam; omega, by show 2 * T.lam ≤ 2 * β T.ask.c + 1; omega, R.big, R.bound⟩
          · exact R) (by
          rcases cov with c | ⟨T, hT, p, p1, p2, p3⟩
          · exact Or.inl c
          · refine Or.inr ⟨_, List.mem_map_of_mem hT, p, ?_⟩
            rw [(next_job G.box j v T).1]; exact ⟨p1, p2, p3⟩) (by omega)
      refine ⟨b1, by rw [← jb]; exact b2, b3, fun T hT q => ?_, ?_⟩
      · obtain ⟨x, x1, x2⟩ := b4 _ (List.mem_map_of_mem hT) (by rw [(next_job G.box j v T).1]; exact q)
        exact ⟨x, x1, by rw [x2, (next_job G.box j v T).1]⟩
      · rw [ks', ← hj] at b5
        set K := sumL ts (fun T => offK G L pr β T + 4) + 5 with hK
        have g1 : (sumL (ts.map (next E G.box L j v)) (fun T => L - Nat.log 2 T.lam) + 1) * K ≤ sumL ts (fun T => L - Nat.log 2 T.lam) * K := Nat.mul_le_mul_right _ ms
        rw [Nat.succ_mul]
        omega

end RangeLIS.Curve.High
