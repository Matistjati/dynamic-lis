import RangeLIS.Curve.HWin
import RangeLIS.Curve.HRight

/-!
# Letter H, proofs 14: one block: what is known of it, its trials, the small list programs

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)
open RangeLIS.BelowHalf.Store (Splits)

variable {ι σ : Type} [DecidableEq ι] {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

/-- **A block at depth `d`.**  `full`: there are at most `d` solved pairs such that every layer that has a contact at all of them (in its cell) is still available where it can be needed. -/
structure NodeOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (d : ℕ) (N : Node ι σ) : Prop where
  rng : 0 ≤ N.lo ∧ N.lo < N.hi ∧ N.hi ≤ G.b
  ends : G.d ≤ N.xl ∧ N.xr ≤ G.e
  wins : ∀ i x, N.lo ≤ i → i < N.hi → G.Win i x → N.xl ≤ x ∧ x ≤ N.xr
  lay : ∀ Y ∈ N.lay, LayOk G I N.lo N.hi Y
  nodup : (N.lay.map Lay.c).Nodup
  full : ∃ S : List (ℤ × ℤ), S.length ≤ d ∧ (∀ s ∈ S, 0 ≤ s.1 ∧ s.1 < G.b ∧ G.Win s.1 s.2) ∧ ∀ i x c, N.lo ≤ i → i < N.hi → G.Win i x → c ∈ G.vis → G.In c i x → (G.box c).p0 ≤ (G.box c).p1 →
    (∀ s ∈ S, G.In c s.1 s.2 → ∃ p, G.Contact c s.1 s.2 p) → ∃ Y ∈ N.lay, Y.c = c

/-- One block is before another: requests, sites, and in every common layer the separators. -/
def Before (N N' : Node ι σ) : Prop := N.hi ≤ N'.lo ∧ N.xr ≤ N'.xl ∧ ∀ Y ∈ N.lay, ∀ Y' ∈ N'.lay, Y.c = Y'.c → ∃ r l', Y.r = some r ∧ Y'.l = some l' ∧ r.i ≤ l'.i

/-- **What one step does**: a right answer for the middle request, and children that are right one depth below, inside the block. -/
structure StepOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (D miss d : ℕ) (N : Node ι σ) (a : Ans ι) (ch : List (Node ι σ)) : Prop where
  i : a.i = N.mid
  right : G.Right D miss a
  kids : ∀ K ∈ ch, NodeOk G I (d + 1) K ∧ (N.lo ≤ K.lo ∧ K.hi ≤ N.hi) ∧ (N.xl ≤ K.xl ∧ K.xr ≤ N.xr) ∧ (∀ Y' ∈ K.lay, ∃ Y ∈ N.lay, From Y Y') ∧ 2 * (K.hi - K.lo) ≤ N.hi - N.lo
  apart : ch.Pairwise Before
  cover : ∀ i, N.lo ≤ i → i < N.hi → i = N.mid ∨ ∃ K ∈ ch, K.lo ≤ i ∧ i < K.hi
  count : sumL ch (fun K => (K.hi - K.lo).toNat) + 1 = (N.hi - N.lo).toNat
  pot : ∀ c, sumL ch (fun K => sumC c (Lay.pot G) K.lay) ≤ sumC c (Lay.load G N.mid) N.lay

/-! ### List programs -/

theorem zipL_spec {α β : Type} : ∀ (l : List α) (r : List β), (zipL l r).val = l.zip r ∧ (zipL l r).cost ≤ l.length + 1
  | [], r => ⟨by simp [zipL], by simp [zipL]⟩
  | a :: l, [] => ⟨by simp [zipL], by simp [zipL]⟩
  | a :: l, b :: r => by
    obtain ⟨h1, h2⟩ := zipL_spec l r
    unfold zipL
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons, h1]
    exact ⟨rfl, by omega⟩

theorem lowL_spec : ∀ (l : List ℤ) (o : Option ℤ), (∀ x, o = some x → ∃ m, (lowL l o).val = some m ∧ m ≤ x) ∧ (∀ a ∈ l, ∃ m, (lowL l o).val = some m ∧ m ≤ a) ∧
    (∀ m, (lowL l o).val = some m → o = some m ∨ m ∈ l) ∧ (lowL l o).cost = l.length + 1
  | [], o => ⟨fun x h => ⟨x, h, le_rfl⟩, fun a h => by simp at h, fun m h => Or.inl h, rfl⟩
  | a :: l, o => by
    obtain ⟨h1, h2, h3, h4⟩ := lowL_spec l (some (o.elim a (min a)))
    have e : lowL (a :: l) o = (do tick; lowL l (some (o.elim a (min a)))) := rfl
    rw [e]
    simp only [val_bind, cost_bind, cost_tick, List.length_cons]
    obtain ⟨m, m1, m2⟩ := h1 _ rfl
    refine ⟨fun x hx => ⟨m, m1, ?_⟩, fun b hb => ?_, fun m' hm => ?_, by omega⟩
    · rw [hx, Option.elim_some] at m2; exact m2.trans (min_le_right _ _)
    · rcases List.mem_cons.1 hb with rfl | hb
      · refine ⟨m, m1, ?_⟩
        rcases o with - | x
        · exact m2
        · exact m2.trans (min_le_left _ _)
      · exact h2 b hb
    · rcases h3 m' hm with q | q
      · rcases o with - | x
        · exact Or.inr (by rw [Option.elim_none, Option.some.injEq] at q; rw [q]; exact List.mem_cons_self)
        · simp only [Option.elim_some, Option.some.injEq] at q
          rcases min_choice a x with r | r
          · exact Or.inr (by rw [← q, r]; exact List.mem_cons_self)
          · exact Or.inl (by rw [← q, r])
      · exact Or.inr (List.mem_cons_of_mem _ q)

/-- The least site. -/
theorem lowest_spec {v x : ℤ} {o : Option (ℤ × ℤ)} {xs : List ℤ} (h1 : ∀ y ∈ xs, x ≤ y) (h2 : ∀ q, o = some q → q.1 = v → x ≤ q.2) (h3 : x ∈ xs ∨ ∃ q, o = some q ∧ q.1 = v ∧ q.2 = x) :
    (lowest v o xs).val = x ∧ (lowest v o xs).cost ≤ xs.length + 1 := by
  obtain ⟨l1, l2, l3, l4⟩ := lowL_spec xs (o.elim none fun q => if q.1 = v then some q.2 else none)
  have a : ∃ m, (lowL xs (o.elim none fun q => if q.1 = v then some q.2 else none)).val = some m ∧ m ≤ x := by
    rcases h3 with q | ⟨q, rfl, q2, q3⟩
    · exact l2 x q
    · exact l1 x (by rw [Option.elim_some, if_pos q2, q3])
  obtain ⟨m, m1, m2⟩ := a
  have b : x ≤ m := by
    rcases l3 m m1 with q | q
    · rcases o with - | o
      · simp at q
      · rw [Option.elim_some] at q
        split_ifs at q with k
        rw [Option.some.injEq] at q
        rw [← q]; exact h2 o rfl k
    · exact h1 m q
  unfold lowest
  simp only [val_bind, cost_bind, val_pure, cost_pure, m1, l4]
  exact ⟨le_antisymm m2 b, by omega⟩

theorem report_spec (x : ℤ) : ∀ l : List (Offer ι σ × ℤ), (∀ c p, (c, p) ∈ (report x l).val ↔ ∃ q ∈ l, q.2 = x ∧ q.1.T.ask.c = c ∧ q.1.p = p) ∧ (report x l).val.length ≤ l.length ∧ (report x l).cost ≤ l.length + 1
  | [] => ⟨fun c p => by simp [report], by simp [report], by simp [report]⟩
  | (o, y) :: l => by
    obtain ⟨h1, h2, h3⟩ := report_spec x l
    unfold report
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨fun c p => ?_, ?_, by omega⟩
    · split_ifs with k
      · rw [List.mem_cons, h1 c p]
        constructor
        · rintro (e | ⟨q, q1, q2⟩)
          · cases e; exact ⟨_, List.mem_cons_self, k, rfl, rfl⟩
          · exact ⟨q, List.mem_cons_of_mem _ q1, q2⟩
        · rintro ⟨q, q1, q2, q3, q4⟩
          rcases List.mem_cons.1 q1 with rfl | q1
          · left; rw [← q3, ← q4]
          · exact Or.inr ⟨q, q1, q2, q3, q4⟩
      · rw [h1 c p]
        constructor
        · rintro ⟨q, q1, q2⟩; exact ⟨q, List.mem_cons_of_mem _ q1, q2⟩
        · rintro ⟨q, q1, q2⟩
          rcases List.mem_cons.1 q1 with rfl | q1
          · exact absurd q2.1 k
          · exact ⟨q, q1, q2⟩
    · split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- The reported layers are, in this order, among the layers of the offers. -/
theorem report_names (x : ℤ) : ∀ l : List (Offer ι σ × ℤ), ((report x l).val.map Prod.fst).Sublist (l.map fun q => q.1.T.ask.c)
  | [] => .slnil
  | (o, y) :: l => by
    have h := report_names x l
    unfold report
    simp only [val_bind, val_pure, List.map_cons]
    split_ifs
    · exact h.cons₂ _
    · exact h.cons _

/-- The offers belong to different layers of the block, so no layer is reported twice. -/
theorem offers_names {ys : List (Lay ι σ)} (h : (ys.map Lay.c).Nodup) {bx : ι → LayerBox} {i s0 s1 : ℤ} {p : Lay ι σ → Bool} {os : List (Offer ι σ)}
    (hs : (os.map fun x => x.T.toJob).Sublist ((ys.filter p).map (jobOf E bx i s0 s1))) (x : ℤ) (xs : List ℤ) : ((report x (os.zip xs)).val.map Prod.fst).Nodup := by
  have e1 : ∀ (l : List (Offer ι σ)) (l' : List ℤ), ((l.zip l').map fun q => q.1.T.ask.c).Sublist ((l.map fun x => x.T.toJob).map fun J => J.ask.c) := by
    intro l
    induction l with
    | nil => intro l'; simp
    | cons b l ih =>
      intro l'
      cases l' with
      | nil => simp
      | cons b' l' => exact (ih l').cons₂ _
  have e2 : ((ys.filter p).map (jobOf E bx i s0 s1)).map (fun J => J.ask.c) = (ys.filter p).map Lay.c := by
    rw [List.map_map]
    exact List.map_congr_left fun Y _ => by show (jobOf E bx _ _ _ Y).ask.c = _; rw [jobOf_ask]; rfl
  have e3 := hs.map fun J => J.ask.c
  rw [e2] at e3
  exact (h.sublist (List.filter_sublist.map _)).sublist (((report_names x _).trans (e1 os xs)).trans e3)

/-! ### The trials of a block -/

theorem sumC_eq {f : Lay ι σ → ℕ} : ∀ {l : List (Lay ι σ)}, (l.map Lay.c).Nodup → ∀ {Y}, Y ∈ l → sumC Y.c f l = f Y
  | [], _, _, h => by simp at h
  | Z :: l, nd, Y, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [show sumC Y.c f (Z :: l) = (if Z.c = Y.c then f Z else 0) + sumC Y.c f l from sumL_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have : sumC Y.c f l = sumL l fun _ => 0 := sumL_congr fun X hX => if_neg fun e : X.c = Y.c => n1 (e ▸ List.mem_map_of_mem hX)
      rw [this, sumL_const, if_pos rfl]; omega
    · rw [if_neg fun e : Z.c = Y.c => n1 (e ▸ List.mem_map_of_mem h), sumC_eq n2 h]; omega

/-- The bound (3) by layers. -/
abbrev Node.beta (G : Group ι) (N : Node ι σ) (c : ι) : ℕ := sumC c (Lay.load G N.mid) N.lay

theorem Node.mid_rng {N : Node ι σ} {d : ℕ} (hN : NodeOk G I d N) : N.lo ≤ N.mid ∧ N.mid < N.hi := by
  have := hN.rng
  unfold Node.mid; omega

/-- The trials that are prepared from the jobs and their runs. -/
def trials (E : Reads ι σ) (L : ℕ) (js : List (Job ι σ)) (rs : List (List Piece)) : List (Trial ι σ) := (js.zip rs).map fun q => (trial E L q.1 q.2).val

theorem zip_map_fst {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {r : List β}, List.Forall₂ R l r → (l.zip r).map Prod.fst = l
  | _, _, .nil => rfl
  | _, _, .cons _ h => by rw [List.zip_cons_cons, List.map_cons, zip_map_fst h]

section

variable (h : G.Ok t) (hE : E.Good G I F pr) {d : ℕ} {N : Node ι σ} (hN : NodeOk G I d N) (hf : ∀ Y ∈ N.lay, Fuel G L N.mid Y)
  {js : List (Job ι σ)} (hjs : js = (N.lay.filter fun Y => Y.On G.box (G.j N.mid) (N.s0 G.dl) (N.s1 G.dh)).map (jobOf E G.box N.mid (N.s0 G.dl) (N.s1 G.dh)))
  {rs : List (List Piece)} (hrs : List.Forall₂ (fun J r => Splits (Known G J) J.ask.hi J.ask.lo r) js rs)

include h hE hN hjs in
theorem node_jobs : (∀ J ∈ js, ∃ Y ∈ N.lay, Y.On G.box (G.j N.mid) (N.s0 G.dl) (N.s1 G.dh) ∧ J = jobOf E G.box N.mid (N.s0 G.dl) (N.s1 G.dh) Y ∧ JobOk G I J) ∧ js.length ≤ t := by
  have m := Node.mid_rng hN
  have a : ∀ J ∈ js, ∃ Y ∈ N.lay, Y.On G.box (G.j N.mid) (N.s0 G.dl) (N.s1 G.dh) ∧ J = jobOf E G.box N.mid (N.s0 G.dl) (N.s1 G.dh) Y ∧ JobOk G I J := fun J hJ => by
    rw [hjs] at hJ
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hJ
    obtain ⟨y1, y2⟩ := List.mem_filter.1 hY
    have on := of_decide_eq_true y2
    exact ⟨Y, y1, on, rfl, jobOf_ok h hE hN.rng.1 hN.rng.2.2 m.1 m.2 (hN.lay Y y1) on⟩
  refine ⟨a, ?_⟩
  have e : js.map (fun J => J.ask.c) = (N.lay.filter fun Y => Y.On G.box (G.j N.mid) (N.s0 G.dl) (N.s1 G.dh)).map Lay.c := by
    rw [hjs, List.map_map]; exact List.map_congr_left fun Y _ => by show (jobOf E G.box _ _ _ Y).ask.c = _; rw [jobOf_ask]; rfl
  have nd : (js.map fun J => J.ask.c).Nodup := by rw [e]; exact hN.nodup.sublist (List.filter_sublist.map _)
  have sub : (js.map fun J => J.ask.c) ⊆ G.vis.filter fun c => (G.box c).a ≤ N.mid ∧ N.mid < (G.box c).e := fun c hc => by
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hc
    obtain ⟨Y, y1, y2, rfl, y3⟩ := a J hJ
    have := y3.req
    rw [jobOf_ask] at this
    exact List.mem_filter.2 ⟨y3.vis, by rw [jobOf_ask]; exact decide_eq_true this⟩
  have := (List.subperm_of_subset nd sub).length_le
  rw [List.length_map] at this
  exact this.trans (h.incident N.mid (by have := hN.rng; omega) (by have := hN.rng; omega))

include h hE hN hf hjs hrs in
theorem node_trials : (∀ T ∈ trials E L js rs, RoundOk G I L N.mid (N.beta G) T ∧ T.lam = 1) ∧ (trials E L js rs).map Trial.toJob = js ∧
    sumL (js.zip rs) (fun q => (trial E L q.1 q.2).cost) ≤ js.length * (L * (pr + 1) + 3) + sumL rs List.length * (8 * pr + 3) ∧ sumL (trials E L js rs) (fun T => T.cuts.length) ≤ 2 * sumL rs List.length := by
  have m := Node.mid_rng hN
  obtain ⟨n1, n2⟩ := node_jobs h hE hN hjs
  have zp : ∀ q : Job ι σ × List Piece, q ∈ js.zip rs → Splits (Known G q.1) q.1.ask.hi q.1.ask.lo q.2 := fun q hq => (List.forall₂_iff_zip.1 hrs).2 hq
  have one : ∀ q ∈ js.zip rs, RoundOk G I L N.mid (N.beta G) (trial E L q.1 q.2).val ∧ (trial E L q.1 q.2).val.toJob = q.1 ∧ (trial E L q.1 q.2).val.lam = 1 ∧ (trial E L q.1 q.2).val.cuts.length ≤ 2 * q.2.length ∧
      (trial E L q.1 q.2).cost ≤ L * (pr + 1) + q.2.length * (8 * pr + 3) + 3 := fun q hq => by
    obtain ⟨Y, y1, on, y2, y3⟩ := n1 q.1 (List.of_mem_zip hq).1
    have ea : q.1.ask = Y.box G.box N.mid (N.s0 G.dl) (N.s1 G.dh) := by rw [y2, jobOf_ask]
    have hc : q.1.ask.c = Y.c := by rw [ea]; rfl
    have hi : q.1.ask.i = N.mid := by rw [ea]; rfl
    obtain ⟨f1, f2⟩ := hf Y y1
    obtain ⟨a1, a2, a3, a4, a5⟩ := trial_spec h hE y3 (L := L) (rs := q.2) (by rw [hc]; exact f1) (zp q hq)
    have be : N.beta G Y.c = Y.load G N.mid := sumC_eq hN.nodup y1
    refine ⟨⟨a1, by rw [a2, hi], by rw [a2, hc]; exact f1, by rw [a3], by rw [a3]; omega, by rw [a2, hc, be]; exact f2, fun lam p p1 p2 p3 p4 => ?_⟩, a2, a3, a4, a5⟩
    have cc : (trial E L q.1 q.2).val.ask.c = Y.c := by rw [a2, hc]
    rw [cc] at p1 p2 p4 ⊢
    rw [be]
    refine fail_bound h hE hN.rng.1 hN.rng.2.2 m.1 m.2 (hN.lay Y y1) on a1 (a2.trans y2) p1 p2 ?_ p4
    rw [a2, ea] at p3
    exact p3
  refine ⟨fun T hT => ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hT
    exact ⟨(one q hq).1, (one q hq).2.2.1⟩
  · unfold trials
    rw [List.map_map]
    have : (js.zip rs).map (Trial.toJob ∘ fun q => (trial E L q.1 q.2).val) = (js.zip rs).map Prod.fst := List.map_congr_left fun q hq => (one q hq).2.1
    rw [this, zip_map_fst hrs]
  · have e1 : sumL (js.zip rs) (fun q => L * (pr + 1) + 3 + q.2.length * (8 * pr + 3)) = js.length * (L * (pr + 1) + 3) + sumL rs List.length * (8 * pr + 3) := by
      rw [sumL_add, sumL_const, sumL_mul]
      have l := hrs.length_eq
      have : sumL (js.zip rs) (fun q => q.2.length) = sumL rs List.length := by
        rw [← sumL_map (h := Prod.snd) (f := List.length), List.map_snd_zip (by omega)]
      rw [this, List.length_zip, ← l, min_self]
    rw [← e1]
    exact sumL_le fun q hq => by have := (one q hq).2.2.2.2; omega
  · unfold trials
    rw [sumL_map]
    have : sumL (js.zip rs) (fun q => q.2.length * 2) = sumL rs List.length * 2 := by
      rw [sumL_mul, ← sumL_map (h := Prod.snd) (f := List.length), List.map_snd_zip (by have := hrs.length_eq; omega)]
    have := sumL_le (l := js.zip rs) (f := fun q => (trial E L q.1 q.2).val.cuts.length) (g := fun q => q.2.length * 2) fun q hq => by have := (one q hq).2.2.2.1; omega
    omega

end

end RangeLIS.Curve.High
