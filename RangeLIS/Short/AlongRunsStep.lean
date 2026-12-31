import RangeLIS.Short.AlongRunsDefs

/-!
# The short proof, §11.3: lem:along (b), one depth

`Moment.solve`: columns are solved.  `mixT_spec`: finished, or cut.  `Moment.refused`: "by lem:refusal and lem:patch-list at each depth `≲ k + P` intervals are not finished"; here at most `ν + φ + 4 k`, for runs of `ΔF` that need not be joined.
`Moment.step`: one depth keeps `RunInv`, its turns are right, and its time.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open OldRow (Old Req)

variable {τ : Type} {E : Old τ} {X : Axis} {F σ g F' σ' g' : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {Q : Screen} {k m κ φ ρ d W : ℕ}

theorem Moment.ends (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) : ∀ {rs : List Req} {A : List (ℤ × ℤ)}, (∀ R ∈ rs, X.Has R.i R.z) → List.Forall₂ (fun (R : Req) p => First X F' σ' g' R.i R.z p.1 ∧ p.2 = g' R.i R.z) rs A →
    List.Forall₂ (fun (R : Req) e => EndOk X F σ g F' σ' g' R.i e ∧ e.z = R.z) rs (endsT E rs A).val ∧ (endsT E rs A).cost ≤ (2 * κ + 1) * rs.length + 1
  | [], [], _, _ => ⟨List.Forall₂.nil, by simp [endsT]⟩
  | R :: rs, p :: A, h, List.Forall₂.cons a b => by
    obtain ⟨i1, i2⟩ := H.ends (fun R hR => h R (List.mem_cons_of_mem _ hR)) b
    have hR := h R List.mem_cons_self
    obtain ⟨s1, s2⟩ := H.live.start R.i hR.1.1 hR.1.2
    obtain ⟨o1, o2, -, o4⟩ := (H.live.live R.i hR.1.1 hR.1.2).ask _ _ _ s1 (H.old.top R.i hR.1.1 hR.1.2) R.z (col_full.2 hR.2)
    simp only [endsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨List.Forall₂.cons ⟨⟨hR, a.1, o2, ?_⟩, rfl⟩ i1, ?_⟩
    · simp only [a.2, o1]
    · rw [Nat.mul_succ]; omega

/-- The time of `solveT` for `n` columns with `ν` runs. -/
def solveN (k κ φ ρ d W n ν : ℕ) : ℕ := pointsN k κ φ ρ d W n ν + (2 * κ + 1) * n + 1

theorem solveN_mono {k κ φ ρ d W n n' ν ν' : ℕ} (h : n ≤ n') (h' : ν ≤ ν') : solveN k κ φ ρ d W n ν ≤ solveN k κ φ ρ d W n' ν' := by
  unfold solveN pointsN linesC; gcongr

theorem Moment.solve (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) {rs : List Req} (L : Listed X F F' σ' g' rs) (len : rs.length + 1 ≤ 2 ^ W) :
    List.Forall₂ (fun (R : Req) e => EndOk X F σ g F' σ' g' R.i e ∧ e.z = R.z) rs (solveT E X Q d W rs).val ∧ (solveT E X Q d W rs).cost ≤ solveN (k + m) κ φ ρ d W rs.length (runsOf rs) := by
  obtain ⟨a1, a2⟩ := H.points L len
  obtain ⟨b1, b2⟩ := H.ends L.has a1
  simp only [solveT, val_bind, cost_bind]
  exact ⟨b1, by unfold solveN; omega⟩

/-! ### Finished or cut -/

/-- What an interval becomes. -/
def MixOk (X : Axis) (F σ g F' σ' g' : Mat) (S : Strip) (U : Turn Strip (List Piece) Unit) : Prop :=
  (∃ t B, ServOk σ σ' S t ∧ S.judge t = some B ∧ U = .done B) ∨
    ∃ e, S.a.z + 1 < S.b.z ∧ EndOk X F σ g F' σ' g' S.i e ∧ e.z = (S.a.z + S.b.z) / 2 ∧ U = .split ⟨S.i, S.a, e, cutLow e.s S.runs⟩ ⟨S.i, e, S.b, cutHigh e.s S.runs⟩ ()

theorem mixT_spec : ∀ {L : List Strip} {T : List (Option ℤ)} {es : List End}, List.Forall₂ (ServOk σ σ') L T → (∀ S ∈ L, S.a.z ≤ S.b.z) → List.Forall₂ (fun (R : Req) e => EndOk X F σ g F' σ' g' R.i e ∧ e.z = R.z) (askT L T).val es →
    List.Forall₂ (MixOk X F σ g F' σ' g') L (mixT L T es).val ∧ (mixT L T es).val.countP Turn.isSplit = (askT L T).val.length ∧ (mixT L T es).cost ≤ 4 * stripRuns L + 5 * L.length + 1
  | [], [], _, _, _, _ => ⟨by simp [mixT], by simp [mixT, askT], by simp [mixT]⟩
  | S :: L, t :: T, es, List.Forall₂.cons a b, le, he => by
    have le' := fun S hS => le S (List.mem_cons_of_mem _ hS)
    rcases j : S.judge t with _ | B
    · have j' := j
      unfold Strip.judge at j'
      split_ifs at j' with c1 c2
      simp only [askT, val_bind, val_pure, j, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he
      obtain _ | ⟨e1, e2⟩ := he
      rename_i e es
      obtain ⟨i1, i2, i3⟩ := mixT_spec b le' e2
      obtain ⟨l1, l2⟩ := cutLowT_spec e.s S.runs
      obtain ⟨h1, h2⟩ := cutHighT_spec e.s S.runs
      simp only [mixT, askT, j, val_bind, cost_bind, cost_tick, val_pure, cost_pure, l1, h1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_cons, stripRuns, List.map_cons, List.sum_cons] at i3 ⊢
      refine ⟨List.Forall₂.cons (Or.inr ⟨e, by have := le S List.mem_cons_self; omega, e1.1, e1.2, rfl⟩) i1, ?_, by omega⟩
      rw [List.countP_cons_of_pos (by rfl), i2]
    · simp only [askT, val_bind, val_pure, j, Option.isSome_some, ↓reduceIte] at he
      obtain ⟨i1, i2, i3⟩ := mixT_spec b le' he
      simp only [mixT, askT, j, val_bind, cost_bind, cost_tick, val_pure, cost_pure, Option.isSome_some, ↓reduceIte, List.length_cons, stripRuns, List.map_cons, List.sum_cons] at i3 ⊢
      refine ⟨List.Forall₂.cons (Or.inl ⟨t, B, a, j, rfl⟩) i1, ?_, by omega⟩
      rw [List.countP_cons_of_neg (by simp [Turn.isSplit]), i2]

/-- The numbers of an interval are right for the test of lem:hull. -/
theorem StripOk.item {S : Strip} (h : StripOk X F σ g F' σ' g' S) {t : Option ℤ} (ht : ServOk σ σ' S t) : (S.item t).Good X F σ g F' σ' g' where
  box := box_full.2 ⟨⟨le_rfl, h.le⟩, h.fst.has.1, h.fst.has.2.1, h.lst.has.2.2⟩
  old := ⟨h.fst.old, h.lst.old⟩
  new := ⟨h.fst.new, h.lst.new⟩
  fam c hc i s p := by
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := p
    have p1 : S.i ≤ i := p1
    have p2 : i ≤ S.i := p2
    obtain rfl : i = S.i := le_antisymm p2 p1
    exact constOf_some h.runs hc s p3 p4
  sco c hc s z p := ht c hc s z p
  fst := h.fst.gain
  lst := h.lst.gain

/-- The runs of an interval that is finished are right. -/
theorem judge_right (P : Product X F σ g) (P' : Product X F' σ' g') {S : Strip} (h : StripOk X F σ g F' σ' g' S) {t : Option ℤ} (ht : ServOk σ σ' S t) {B : List Piece} (hB : S.judge t = some B) :
    Splits (fun z => g' S.i z - g S.i z) (S.b.z - 1) S.a.z B ∧ B.length ≤ 1 := by
  unfold Strip.judge at hB
  have le := h.le
  split_ifs at hB with c1 c2
  · rw [← Option.some.inj hB]
    exact ⟨show S.b.z - 1 < S.a.z by omega, Nat.zero_le _⟩
  · rw [← Option.some.inj hB, show S.b.z - 1 = S.a.z by omega]
    refine ⟨splits_one le_rfl fun i h1 h2 => ?_, le_rfl⟩
    rw [le_antisymm h2 h1]; exact h.fst.gain.symm
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hB
    exact ⟨splits_one (by omega) fun z h1 h2 => accept_right P P' (h.item ht) hc S.i z ⟨⟨le_rfl, le_rfl⟩, h1, by show z ≤ S.b.z; omega⟩, le_rfl⟩

/-- **"By lem:refusal and lem:patch-list … `≲ k + P` intervals are not finished."** -/
theorem Moment.refused (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) {L : List Strip} {T : List (Option ℤ)} (ok : ∀ S ∈ L, StripOk X F σ g F' σ' g' S) (ord : L.Pairwise Strip.Before)
    (hT : List.Forall₂ (ServOk σ σ') L T) (fl : T.countP Option.isNone ≤ φ) : (askT L T).val.length ≤ breaks L + φ + 4 * (k + m) := by
  have len := hT.length_eq
  rw [(askT_num len).1]
  have good : ∀ J ∈ List.zipWith Strip.item L T, J.Good X F σ g F' σ' g' := fun J hJ => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hJ
    rw [List.length_zipWith] at hi
    rw [List.getElem_zipWith]
    exact (ok _ (List.getElem_mem _)).item (hT.get (i := i) (by omega) (by omega))
  have o : Ordered ((List.zipWith Strip.item L T).map Item.box) := by
    refine List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_)
    rw [List.length_zipWith] at hi hj
    rw [List.getElem_zipWith, List.getElem_zipWith]
    exact List.pairwise_iff_getElem.1 ord i j (by omega) (by omega) hij
  have r := refused_le H.axes H.change H.old H.new o good
  have r1 : (List.zipWith Strip.item L T).countP (fun J => J.tσ.isNone) ≤ φ := (countP_zipWith (f := Strip.item) (p := fun J => J.tσ.isNone) (q := Option.isNone) (fun _ _ h => h) L T).trans fl
  have r2 : (List.zipWith Strip.item L T).countP (fun J => J.tF.isNone) ≤ breaks L := by
    have one : ∀ S ∈ L, 1 ≤ S.runs.length := fun S hS => splits_pos (ok S hS).runs ((ok S hS).rows H.new)
    clear r r1 o good fl hT ord ok
    induction L generalizing T with
    | nil => simp
    | cons S L ih =>
      cases T with
      | nil => simp
      | cons t T =>
        have ih := ih (T := T) (by simpa using len) fun S hS => one S (List.mem_cons_of_mem _ hS)
        have := one S List.mem_cons_self
        have e : (S.item t).tF = constOf S.runs := rfl
        simp only [List.zipWith_cons_cons, List.countP_cons, breaks, List.map_cons, List.sum_cons, e] at ih ⊢
        have kk : ∀ P : List Piece, 1 ≤ P.length → (constOf P).isNone = true → 1 ≤ P.length - 1 := fun P => by
          match P with
          | [] => simp
          | [p] => simp [constOf]
          | p :: q :: P => simp
        have := kk S.runs this
        split_ifs with c
        · have := this c; omega
        · omega
  refine (List.countP_mono_left fun J _ hJ => ?_).trans (r.trans (by omega : _ ≤ breaks L + φ + 4 * (k + m)))
  simp only [Bool.and_eq_true] at hJ
  exact hJ.1

/-! ### One depth -/

/-- The list at a depth: at most `N` intervals, `ν` breaks in the runs. -/
structure RunInv (X : Axis) (F σ g F' σ' g' : Mat) (N ν : ℕ) (n : ℕ) (L : List Strip) : Prop where
  ok : ∀ S ∈ L, StripOk X F σ g F' σ' g' S
  short : ∀ S ∈ L, 2 * (S.b.z - S.a.z) ≤ 2 ^ n ∧ 1 ≤ n
  ord : L.Pairwise Strip.Before
  breaks : breaks L ≤ ν
  len : L.length ≤ N

/-- The answer for an interval: the runs of `Δg` without the last column. -/
def RunOk (g g' : Mat) (S : Strip) (B : List Piece) : Prop := Splits (fun z => g' S.i z - g S.i z) (S.b.z - 1) S.a.z B

/-- The time of one depth. -/
def stepN (k κ φ ρ d W N ν : ℕ) : ℕ := κ * (N + 1) + ρ + solveN k κ φ ρ d W N (ν + N) + 4 * (ν + N) + 7 * N + 3

theorem Moment.step (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) {N ν n : ℕ} {L : List Strip} (hN : 2 * (ν + φ + 4 * (k + m)) ≤ N) (hW : N + 1 ≤ 2 ^ W) (R : RunInv X F σ g F' σ' g' N ν (n + 1) L) :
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
  obtain ⟨s1, s2⟩ := H.solve asked (by omega)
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

end RangeLIS.Short
