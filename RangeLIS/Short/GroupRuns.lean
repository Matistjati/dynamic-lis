import RangeLIS.Short.AlongText

/-!
# Short proof: lem:along (b) without a bound of the flags in the depth

`Moment.runs` asks for a depth `W` with `ℓ + 2 (ν + φ + 4k) < 2 ^ W`.  A program for a group does not know the number `φ` of flags.  But the requests of one depth are the middles of intervals that follow each other, so there are at most as many as columns (`ask_few`).  The two proofs are those of `AlongRunsStep.lean` and `AlongRuns.lean`, with this bound.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.High (sumL sumL_cons)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open OldRow (Old Req)

variable {τ : Type} {E : Old τ} {X : Axis} {F σ g F' σ' g' : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {Q : Screen} {k m κ φ ρ d W : ℕ}

theorem judge_long {S : Strip} {t : Option ℤ} (h : ¬(S.judge t).isSome) (le : S.a.z ≤ S.b.z) : S.a.z + 1 < S.b.z := by
  unfold Strip.judge at h
  split_ifs at h <;> first | (simp at h; done) | omega

/-- The middles that are asked grow strictly. -/
theorem ask_climb : ∀ {L : List Strip} {T : List (Option ℤ)}, (∀ S ∈ L, S.a.z ≤ S.b.z) → L.Pairwise Strip.Before → (askT L T).val.Pairwise fun R R' => R.z < R'.z
  | [], T, _, _ => by cases T <;> simp [askT]
  | S :: L, [], _, _ => by simp [askT]
  | S :: L, t :: T, h, o => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
    have ih := ask_climb (L := L) (T := T) (fun S hS => h S (List.mem_cons_of_mem _ hS)) o2
    simp only [askT, val_bind, val_pure]
    split_ifs with c
    · exact ih
    · refine List.pairwise_cons.2 ⟨fun R hR => ?_, ih⟩
      obtain ⟨S', h1, rfl⟩ := askT_mem R hR
      have := (o1 S' h1).2; have := h S' (List.mem_cons_of_mem _ h1)
      have := judge_long c (h S List.mem_cons_self)
      simp only [Strip.ask]; omega

theorem ask_few {L : List Strip} {T : List (Option ℤ)} (ok : ∀ S ∈ L, StripOk X F σ g F' σ' g' S) (o : L.Pairwise Strip.Before) (hW : X.c₁ - X.c₀ + 2 ≤ 2 ^ W) : (askT L T).val.length + 1 ≤ 2 ^ W := by
  have c := ask_climb (T := T) (fun S hS => (ok S hS).le) o
  have r : ∀ R ∈ (askT L T).val, X.c₀ ≤ R.z ∧ R.z ≤ X.c₁ := fun R hR => by
    obtain ⟨S, hS, rfl⟩ := askT_mem R hR
    have := (ok S hS).fst.has.2; have := (ok S hS).lst.has.2; have := (ok S hS).le
    simp only [Strip.ask]; omega
  have l := One.length_climb (fun R : Req => R.z) _ c.isChain r
  have u : (X.c₁ + 1 - ((askT L T).val.head?.elim X.c₁ fun R => R.z)) ≤ X.c₁ - X.c₀ + 1 ∨ (askT L T).val = [] := by
    cases e : (askT L T).val with
    | nil => exact Or.inr rfl
    | cons R M => left; have := r R (by rw [e]; simp); simp only [List.head?_cons, Option.elim_some]; omega
  have p : (1 : ℤ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
  have key : (((askT L T).val.length + 1 : ℕ) : ℤ) ≤ ((2 ^ W : ℕ) : ℤ) := by
    push_cast
    rcases u with u | u
    · rcases le_or_gt 1 (X.c₁ - X.c₀ + 1) with z | z
      · omega
      · have : (askT L T).val = [] := List.eq_nil_iff_forall_not_mem.2 fun R hR => by have := r R hR; omega
        rw [this]; simpa using p
    · rw [u]; simpa using p
  exact_mod_cast key

theorem Moment.step' (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) {N ν n : ℕ} {L : List Strip} (hN : 2 * (ν + φ + 4 * (k + m)) ≤ N) (hW : X.c₁ - X.c₀ + 2 ≤ 2 ^ W) (R : RunInv X F σ g F' σ' g' N ν (n + 1) L) :
    (List.Forall₂ (Fits (RunOk g g') fun _ => appendL) L (runStep E X Q d W L).val ∧ RunInv X F σ g F' σ' g' N ν n (kids (runStep E X Q d W L).val)) ∧
      ((runStep E X Q d W L).cost ≤ stepN (k + m) κ φ ρ d W N ν ∧ (runStep E X Q d W L).val.length ≤ N ∧ own (runStep E X Q d W L).val ≤ N) := by
  have rows : ∀ S ∈ L, S.a.s ≤ S.b.s := fun S hS => (R.ok S hS).rows H.new
  obtain ⟨t1, t2, t3⟩ := H.screen.test (L.map Strip.box) (fun b hb => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hb
      have h := R.ok S hS
      exact box_full.2 ⟨⟨rows S hS, h.le⟩, ⟨(best_iff.1 h.fst.new.1).1.1.1, (best_iff.1 h.lst.new.1).1.1.2⟩, h.fst.has.2.1, h.lst.has.2.2⟩)
    (List.pairwise_map.2 (R.ord.imp_of_mem fun {S S'} hS hS' h => ⟨(R.ok S hS).lst.up H.new (R.ok S' hS').fst h.1 h.2, h.2⟩))
  have hT : List.Forall₂ (ServOk σ σ') L (Q.test (L.map Strip.box)).val := (List.forall₂_map_left_iff.1 t1).imp fun _ _ h => h
  rw [List.length_map] at t3
  have asked := ask_listed (T := (Q.test (L.map Strip.box)).val) H.new R.ok R.ord
  have ref := H.refused R.ok R.ord hT t2
  obtain ⟨-, a2, a3⟩ := askT_num hT.length_eq
  have rn : stripRuns L ≤ ν + N := by
    rw [stripRuns_eq fun S hS => splits_pos (R.ok S hS).runs (rows S hS)]
    exact Nat.add_le_add R.breaks R.len
  have br := R.breaks
  have ln := R.len
  obtain ⟨s1, s2⟩ := H.solve asked (ask_few R.ok R.ord hW)
  obtain ⟨m1, m2, m3⟩ := mixT_spec hT (fun S hS => (R.ok S hS).le) s1
  have val : (runStep E X Q d W L).val = (mixT L (Q.test (L.map Strip.box)).val (solveT E X Q d W (askT L (Q.test (L.map Strip.box)).val).val).val).val := by simp only [runStep, val_bind, val_mapL]
  have cost : (runStep E X Q d W L).cost ≤ stepN (k + m) κ φ ρ d W N ν := by
    simp only [runStep, val_bind, cost_bind, val_mapL, cost_mapL]
    have c1 := s2.trans (solveN_mono (n' := N) (ν' := ν + N) (by omega) (a2.trans rn))
    have c2 : κ * (L.length + 1) ≤ κ * (N + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold stepN
    omega
  rw [← val] at m1 m2
  have m1 := forall₂_mem m1
  have cut : ∀ S ∈ L, ∀ e, EndOk X F σ g F' σ' g' S.i e → S.a.z + 1 < S.b.z → e.z = (S.a.z + S.b.z) / 2 →
      StripOk X F σ g F' σ' g' ⟨S.i, S.a, e, cutLow e.s S.runs⟩ ∧ StripOk X F σ g F' σ' g' ⟨S.i, e, S.b, cutHigh e.s S.runs⟩ := fun S hS e he lt hz => by
    have h := R.ok S hS
    have u1 := h.fst.up H.new he le_rfl (by omega)
    have u2 := he.up H.new h.lst le_rfl (by omega)
    refine ⟨⟨h.fst, he, by simp only; omega, cutLow_splits u2 h.runs⟩, ⟨he, h.lst, by simp only; omega, ?_⟩⟩
    have := cutHigh_splits (q := e.s) h.runs
    rwa [max_eq_right u1] at this
  have split : ∀ x y c, Turn.split x y c ∈ (runStep E X Q d W L).val → ∃ S ∈ L, ∃ e, S.a.z + 1 < S.b.z ∧ EndOk X F σ g F' σ' g' S.i e ∧ e.z = (S.a.z + S.b.z) / 2 ∧
      x = ⟨S.i, S.a, e, cutLow e.s S.runs⟩ ∧ y = ⟨S.i, e, S.b, cutHigh e.s S.runs⟩ := fun x y c h => by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 h
    have := m1.get (i := j) (by have := m1.length_eq; omega) hj
    simp only [List.get_eq_getElem] at this
    obtain ⟨hS, ⟨t, B, -, -, e1⟩ | ⟨e, lt, e1, e2, e3⟩⟩ := this
    · rw [he] at e1; cases e1
    · rw [he] at e3
      obtain ⟨rfl, rfl, -⟩ := Turn.split.inj e3
      exact ⟨_, hS, e, lt, e1, e2, rfl, rfl⟩
  refine ⟨⟨m1.imp fun {S U} h => ?_, ⟨fun w hw => ?_, fun w hw => ?_, kids_pairwise R.ord (m1.imp fun {S U} h => ?_), ?_, ?_⟩⟩, cost, ?_, ?_⟩
  · obtain ⟨hS, ⟨t, B, e1, e2, rfl⟩ | ⟨e, lt, e1, e2, rfl⟩⟩ := h
    · exact (judge_right H.old H.new (R.ok S hS) e1 e2).1
    · intro b b' hb hb'
      simp only [RunOk, val_appendL] at hb hb' ⊢
      exact splits_append (m := e.z - 1) (by omega) (by omega) hb (by rw [show e.z - 1 + 1 = e.z by omega]; exact hb')
  · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hw
    obtain ⟨S, hS, e, lt, e1, e2, rfl, rfl⟩ := split x y c h1
    rcases h2 with rfl | rfl
    exacts [(cut S hS e e1 lt e2).1, (cut S hS e e1 lt e2).2]
  · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hw
    obtain ⟨S, hS, e, lt, e1, e2, rfl, rfl⟩ := split x y c h1
    have := (R.short S hS).1
    have two : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
    have even : n = 0 ∨ (2 : ℤ) ∣ 2 ^ n := by rcases n with _ | n; exacts [Or.inl rfl, Or.inr ⟨2 ^ n, by ring⟩]
    have : n ≠ 0 := fun h => by rw [h] at two this; norm_num at this; omega
    rcases h2 with rfl | rfl <;> exact ⟨by simp only; omega, by omega⟩
  · intro x y c hU
    obtain ⟨hS, ⟨t, B, e1, e2, rfl⟩ | ⟨e, lt, e1, e2, rfl⟩⟩ := h
    · cases hU
    · obtain ⟨rfl, rfl, -⟩ := Turn.split.inj hU
      unfold Strip.Before
      exact ⟨⟨le_rfl, le_rfl⟩, fun z h => ⟨⟨h.1, h.2⟩, h.1, by simp only; omega⟩, fun z h => ⟨⟨h.1, by simp only; omega⟩, h.1, h.2⟩⟩
  · refine le_trans ?_ br
    have key : ∀ {M : List Strip} {U : List (Turn Strip (List Piece) Unit)}, List.Forall₂ (fun S U => S ∈ L ∧ MixOk X F σ g F' σ' g' S U) M U → breaks (kids U) ≤ breaks M := by
      intro M U h
      induction h with
      | nil => simp [kids]
      | @cons S u M U h _ ih =>
        obtain ⟨hS, ⟨t, B, e1, e2, rfl⟩ | ⟨e, lt, e1, e2, rfl⟩⟩ := h
        · simp only [kids, breaks, List.map_cons, List.sum_cons] at ih ⊢; omega
        · obtain ⟨p, q⟩ := cut S hS e e1 lt e2
          have p1 := splits_pos p.runs (p.rows H.new)
          have q1 := splits_pos q.runs (q.rows H.new)
          have := cut_length (q := e.s) (R.ok S hS).runs
          simp only [kids, breaks, List.map_cons, List.sum_cons] at ih p1 q1 ⊢; omega
    exact key m1
  · rw [kids_length, m2]; omega
  · rw [← m1.length_eq]; exact ln
  · refine (own_le_length _ 1 fun U hU b hb => ?_).trans (by rw [← m1.length_eq, Nat.one_mul]; exact ln)
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hU
    have := m1.get (i := j) (by have := m1.length_eq; omega) hj
    simp only [List.get_eq_getElem] at this
    rw [he, hb] at this
    obtain ⟨hS, ⟨t, B, e1, e2, e3⟩ | ⟨e, lt, e1, e2, e3⟩⟩ := this
    · rw [Turn.done.inj e3]; exact (judge_right H.old H.new (R.ok _ hS) e1 e2).2
    · cases e3

/-- **lem:along (b)**, as `Moment.runs`; the depth `W` needs only the numbers of columns and boxes. -/
theorem Moment.runs' (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) {Bs : List Span} (h : Spans X F F' σ' g' Bs) {n : ℕ} (hn : ∀ B ∈ Bs, 2 * (B.z₂ - B.z₁) ≤ 2 ^ n) (n1 : 1 ≤ n) (hW : X.c₁ - X.c₀ + 2 ≤ 2 ^ W) (hB : Bs.length + 1 ≤ 2 ^ W) :
    List.Forall₂ (fun (B : Span) P => Runs (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ P) Bs (runsT E X Q n d W Bs).val ∧ tot (runsT E X Q n d W Bs).val ≤ Bs.length + 2 * (k + m) ∧
      (runsT E X Q n d W Bs).cost ≤ runsN (k + m) κ φ ρ n d W Bs.length (spanRuns Bs) := by
  set N := manyN (k + m) φ Bs.length (spanRuns Bs) with hN
  have hN' : N = Bs.length + 2 * (spanRuns Bs + φ + 4 * (k + m)) := hN
  obtain ⟨l1, l2⟩ := H.solve h.left (by rw [List.length_map]; omega)
  obtain ⟨r1, r2⟩ := H.solve h.right (by rw [List.length_map]; omega)
  have e1 : runsOf (Bs.map Span.left) = spanRuns Bs := by simp [runsOf, spanRuns, Span.left, Function.comp_def]
  have e2 : runsOf (Bs.map Span.right) = spanRuns Bs := by simp [runsOf, spanRuns, Span.right, Function.comp_def]
  rw [List.length_map, e1] at l2
  rw [List.length_map, e2] at r2
  obtain ⟨s1, s2, s3⟩ := stripsT_spec (σ := σ) (g := g) H.new (fun B hB => ⟨(h.has B hB).2.2, h.runs B hB, h.mem B hB⟩) ((List.forall₂_map_left_iff.1 l1).imp fun _ _ h => h) ((List.forall₂_map_left_iff.1 r1).imp fun _ _ h => h)
  set L := (stripsT Bs (solveT E X Q d W (Bs.map Span.left)).val (solveT E X Q d W (Bs.map Span.right)).val).val with hL
  have len := s1.length_eq
  have from' : ∀ S ∈ L, ∃ B ∈ Bs, FromSpan X F σ g F' σ' g' B S := fun S hS => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hS
    exact ⟨_, List.getElem_mem (by omega : j < Bs.length), s1.get (i := j) (by omega) hj⟩
  have start : RunInv X F σ g F' σ' g' N (spanRuns Bs) n L := by
    refine ⟨fun S hS => (from' S hS).choose_spec.2.1, fun S hS => ?_, List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_, s2, by omega⟩
    · obtain ⟨B, hB, f⟩ := from' S hS
      have := hn B hB
      rw [f.2.2.1, f.2.2.2]; exact ⟨this, n1⟩
    · have fa := s1.get (i := a) (by omega) ha
      have fb := s1.get (i := b) (by omega) hb
      have := List.pairwise_iff_getElem.1 h.ord a b (by omega) (by omega) hab
      simp only [List.get_eq_getElem] at fa fb
      exact ⟨by rw [fa.2.1, fb.2.1]; exact this.1, by rw [fa.2.2.2, fb.2.2.1]; exact this.2.1⟩
  have step := fun d' M (hM : RunInv X F σ g F' σ' g' N (spanRuns Bs) (d' + 1) M) => H.step' (N := N) (ν := spanRuns Bs) (by omega) hW hM
  have b1 := batch_ok (turn := runStep E X Q d W) (glue := fun _ => appendL) (Ok := RunOk g g') (Inv := RunInv X F σ g F' σ' g' N (spanRuns Bs))
    (fun M hM => by
      match M, hM with
      | [], _ => rfl
      | S :: M, hM => exact absurd (hM.short S List.mem_cons_self).2 (by omega)) (fun d' M _ hM => (step d' M hM).1) n L start
  obtain ⟨b2, b3⟩ := batch_cost (turn := runStep E X Q d W) (Inv := RunInv X F σ g F' σ' g' N (spanRuns Bs)) (C := stepN (k + m) κ φ ρ d W N (spanRuns Bs)) (N := N) (Z := N)
    (fun d' M _ hM => ⟨(step d' M hM).2, (step d' M hM).1.2⟩) n L start
  obtain ⟨c1, c2⟩ := closeT_spec (fun S hS => ⟨(start.ok S hS).le, (start.ok S hS).lst.gain⟩) b1
  have val : (runsT E X Q n d W Bs).val = (closeT L (batchT (runStep E X Q d W) (fun _ => appendL) n L).val).val := by simp only [runsT, val_bind, val_mapL, ← hL]
  have right : List.Forall₂ (fun (B : Span) P => Runs (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ P) Bs (runsT E X Q n d W Bs).val := by
    rw [val]
    refine List.forall₂_iff_get.2 ⟨by rw [len, c1.length_eq], fun j h1 h2 => ?_⟩
    have f := s1.get (i := j) h1 (by omega)
    have r := c1.get (i := j) (by omega) h2
    simp only [List.get_eq_getElem] at f r ⊢
    rw [f.2.1, f.2.2.1, f.2.2.2] at r
    exact r
  refine ⟨right, ?_, ?_⟩
  · -- "at most `ℓ + 2k` of them"
    obtain ⟨ξ, -, -, mg⟩ := H.change.masks H.axes H.old H.new
    have v := masks_sum mg Span.z₁ Span.z₂ (fun B z => (B.i, z)) (Q := Bs) (fun B hB => (h.has B hB).2.2) (fun _ _ _ _ _ h _ => ⟨le_rfl, h⟩) (h.ord.imp fun h => ⟨h.1, h.2.1⟩)
      (fun B hB t t1 t2 => feas_full.2 ⟨(h.has B hB).1.1, (h.has B hB).1.2.1.trans t1, t2.trans (h.has B hB).2.1.2.2⟩)
    have v : sumL Bs (fun B => vary (fun z => g' B.i z - g B.i z - ξ) B.z₁ B.z₂) ≤ 2 * (k + m) := v
    have key : ∀ {Bs : List Span} {A : List (List Piece)}, List.Forall₂ (fun (B : Span) P => Runs (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ P) Bs A → (∀ B ∈ Bs, B.z₁ ≤ B.z₂) →
        tot A ≤ Bs.length + sumL Bs fun B => vary (fun z => g' B.i z - g B.i z - ξ) B.z₁ B.z₂ := by
      intro Bs A h
      induction h with
      | nil => intro _; simp [tot]
      | @cons B P Bs A a _ ih =>
        intro le
        have ih := ih fun B hB => le B (List.mem_cons_of_mem _ hB)
        have r := runs_length (le B List.mem_cons_self) a
        have e : vary (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ = vary (fun z => g' B.i z - g B.i z - ξ) B.z₁ B.z₂ := Finset.sum_congr rfl fun p _ => by congr 1; ring
        rw [sumL_cons]
        simp only [tot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        omega
    exact (key right fun B hB => (h.has B hB).2.2).trans (by omega)
  · simp only [runsT, val_bind, cost_bind, val_mapL, cost_mapL, ← hL]
    unfold runsN
    rw [← hN]
    omega

end RangeLIS.Short
