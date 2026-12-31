import RangeLIS.Curve.PTurn

/-!
# One depth of `lineT` as a whole, and all depths

**Paper:** `lem:frozen`, `lem:group-line`.

`LInv`: what is known of the list of a depth.  The sums `more`, `cross`, `wander` never increase, so at every depth at most `3 H + 2 D + φ c` tasks are halved: `H` counts the runs of the input, `2 D` true changes, `φ c` flags.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First)

variable {ν : Type} {R : Row} {Note : ℤ → ℤ → ν → Prop} {k κ φ D c PG : ℕ} {Q : Desk ν}

/-! ### Lists -/

theorem sum_sublist {α : Type} (f : α → ℕ) {L L' : List α} (h : L.Sublist L') : (L.map f).sum ≤ (L'.map f).sum := (h.map f).sum_le_sum fun _ _ => Nat.zero_le _

theorem forall₂_trans {α β γ : Type} {A : α → β → Prop} {B : β → γ → Prop} : ∀ {L : List α} {M : List β} {N : List γ}, List.Forall₂ A L M → List.Forall₂ B M N → List.Forall₂ (fun a c => ∃ b, A a b ∧ B b c) L N
  | [], [], [], _, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 h2, .cons h3 h4 => .cons ⟨_, h1, h3⟩ (forall₂_trans h2 h4)

theorem forall₂_right {α β : Type} {A : α → β → Prop} {p : β → Prop} (h : ∀ a b, A a b → p b) : ∀ {L : List α} {M : List β}, List.Forall₂ A L M → ∀ b ∈ M, p b
  | _, _, .cons h1 h2, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h _ _ h1
    · exact forall₂_right h h2 b hb

theorem forall₂_sum {α β : Type} {A : α → β → Prop} {f : α → ℕ} {g : β → ℕ} (h : ∀ a b, A a b → g b ≤ f a) : ∀ {L : List α} {M : List β}, List.Forall₂ A L M → (M.map g).sum ≤ (L.map f).sum
  | _, _, .nil => le_rfl
  | _, _, .cons h1 h2 => by
    have := forall₂_sum h h2
    have := h _ _ h1
    simp only [List.map_cons, List.sum_cons]; omega

/-- A number that the parts of a task share. -/
theorem kids_share {α β γ : Type} {A : α → Turn α β γ → Prop} (f : α → ℕ) (h : ∀ a x y g, A a (.split x y g) → f x + f y ≤ f a) : ∀ {L : List α} {T : List (Turn α β γ)}, List.Forall₂ A L T → ((kids T).map f).sum ≤ (L.map f).sum
  | _, _, .nil => le_rfl
  | a :: _, .done _ :: _, .cons _ h2 => by
    have := kids_share f h h2
    simp only [kids, List.map_cons, List.sum_cons]; omega
  | a :: _, .split x y g :: _, .cons h1 h2 => by
    have := kids_share f h h2
    have := h _ _ _ _ h1
    simp only [kids, List.map_cons, List.sum_cons]; omega

/-! ### The calls of the services -/

/-- The order of tasks. -/
def Span.Before (a b : Span) : Prop := a.box.r₂ ≤ b.box.r₁ ∧ a.box.c₂ ≤ b.box.c₁

theorem ask_points (hR : R.Good D) (hk : k < R.g) (hQ : Q.Good R Note k κ φ D c PG) {X : List (Span × Bool)} (hX : ∀ x ∈ X, TaskOk R k x.1 ∧ x.1.j₀ < x.1.j₁) (ord : X.Pairwise fun x y => x.1.Before y.1) (f : Span → ℤ)
    (hf : ∀ s : Span, s.j₀ < s.j₁ → s.j₀ ≤ f s ∧ f s ≤ s.j₁) :
    let r := Q.points (X.map fun x => x.1.probe (f x.1))
    List.Forall₂ (fun (x : Span × Bool) a => R.At k true x.1.i (f x.1) a.pair) X r.val ∧ r.cost ≤ κ * (X.length + (X.map fun x => x.1.runs.length + R.wander k x.1).sum + D + c + 1) + PG := by
  obtain ⟨h1, h2⟩ := hQ.points (X.map fun x => x.1.probe (f x.1)) (by
      refine List.pairwise_map.2 (ord.imp_of_mem fun {x y} hx hy h => ?_)
      obtain ⟨tx, lx⟩ := hX x hx
      obtain ⟨ty, ly⟩ := hX y hy
      have a := hf _ lx
      have b := hf _ ly
      unfold Span.Before Span.box at h
      exact ⟨h.1, a.2.trans (h.2.trans b.1), hR.at_mono hk (tx.feas lx.le le_rfl) (ty.feas le_rfl ly.le) h.1 h.2 tx.true₁ ty.true₀⟩) (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      obtain ⟨tx, lx⟩ := hX x hx
      exact tx.asked hR hk (hf _ lx).1 (hf _ lx).2)
  refine ⟨(forall₂_mem (List.forall₂_map_left_iff.1 h1)).imp fun x a h => ?_, h2.trans ?_⟩
  · obtain ⟨hx, e⟩ := h
    obtain ⟨tx, lx⟩ := hX x hx
    exact hit_true hR hk (tx.feas (hf _ lx).1 (hf _ lx).2) ⟨e.1, e.2.1⟩
  · rw [List.length_map, List.map_map]
    have : (X.map ((fun p : Probe => R.weight k p.i p.x₀ p.x₁ p.runs) ∘ fun x => x.1.probe (f x.1))).sum ≤ (X.map fun x => x.1.runs.length + R.wander k x.1).sum :=
      List.sum_le_sum fun x _ => weight_le x.1 (f x.1)
    gcongr

theorem ask_frozen (hQ : Q.Good R Note k κ φ D c PG) {X : List (Span × Bool)} (hX : ∀ x ∈ X, TaskOk R k x.1 ∧ x.1.j₀ < x.1.j₁) (ord : X.Pairwise fun x y => x.1.Before y.1) (f : Span → ℤ)
    (hf : ∀ s : Span, s.j₀ < s.j₁ → s.j₀ ≤ f s ∧ f s ≤ s.j₁) :
    let r := Q.frozen (X.map fun x => (x.1.i, f x.1))
    List.Forall₂ (fun (x : Span × Bool) a => R.At k false x.1.i (f x.1) a.pair) X r.val ∧ r.cost ≤ κ * (X.length + c + 1) + PG := by
  obtain ⟨h1, h2⟩ := hQ.frozen (X.map fun x => (x.1.i, f x.1)) (by
      refine List.pairwise_map.2 (ord.imp_of_mem fun {x y} hx hy h => ?_)
      have a := hf _ (hX x hx).2
      have b := hf _ (hX y hy).2
      unfold Span.Before Span.box at h
      exact ⟨h.1, a.2.trans (h.2.trans b.1)⟩) (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      obtain ⟨tx, lx⟩ := hX x hx
      exact tx.feas (hf _ lx).1 (hf _ lx).2)
  rw [List.length_map] at h2
  exact ⟨(List.forall₂_map_left_iff.1 h1).imp fun x a e => hit_ice ⟨e.1, e.2.1⟩, h2⟩

/-! ### One depth -/

structure LInv (R : Row) (k N H V : ℕ) (d : ℕ) (L : List Span) : Prop where
  mem : ∀ s ∈ L, TaskOk R k s
  short : ∀ s ∈ L, 2 * (s.j₁ - s.j₀) + 2 ≤ 2 ^ d
  ord : L.Pairwise Span.Before
  len : L.length ≤ N
  more : (L.map Span.more).sum ≤ H
  cross : (L.map Span.cross).sum ≤ 2 * H
  wander : (L.map (R.wander k)).sum ≤ V

/-- The answer of a task: pieces with the values of the change at the next cut. -/
def LineOk (R : Row) (k : ℕ) (s : Span) (P : List Piece) : Prop := Splits (R.turn (k + 1) s.i) s.j₁ s.j₀ P

/-- The tasks and what the four tests say. -/
def judged (L : List Span) (T : List (Option ℤ)) : List (Span × Bool) := List.zipWith (fun s t => (s, s.ready t)) L T

theorem judged_fst : ∀ {L : List Span} {T : List (Option ℤ)}, L.length = T.length → (judged L T).map Prod.fst = L
  | [], [], _ => rfl
  | s :: L, t :: T, h => by
    have := judged_fst (L := L) (T := T) (by simpa using h)
    unfold judged at this ⊢
    rw [List.zipWith_cons_cons, List.map_cons, this]

theorem judged_mem {A : Span → Option ℤ → Prop} {L : List Span} {T : List (Option ℤ)} (h : List.Forall₂ A L T) : ∀ x ∈ judged L T, x.1 ∈ L ∧ ∃ t, A x.1 t ∧ x.2 = x.1.ready t := by
  induction h with
  | nil => intro x hx; simp [judged] at hx
  | @cons s t L T h1 h2 ih =>
    intro x hx
    unfold judged at hx ih
    rw [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨List.mem_cons_self, t, h1, rfl⟩
    · obtain ⟨a, b⟩ := ih x hx
      exact ⟨List.mem_cons_of_mem _ a, b⟩

open Classical in
/-- **How many tasks are halved.** -/
theorem halved_le {M : RangeLIS.BelowHalf.Meet.Mat} : ∀ {L : List Span} {T : List (Option ℤ)}, List.Forall₂ (fun s t => s.ready t = false → 1 ≤ s.more ∨ 1 ≤ s.cross ∨ ¬ Flat M s.box ∨ t = none) L T →
    ((judged L T).filter fun x => !x.2).length ≤ (L.map Span.more).sum + (L.map Span.cross).sum + (L.map Span.box).countP (fun b => decide (¬ Flat M b)) + T.countP Option.isNone
  | _, _, .nil => by simp [judged]
  | s :: L, t :: T, .cons h1 h2 => by
    have ih := halved_le h2
    unfold judged at ih ⊢
    rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, List.map_cons, List.countP_cons, List.countP_cons, List.sum_cons, List.sum_cons]
    cases hr : s.ready t with
    | true => rw [List.filter_cons_of_neg (by simp)]; omega
    | false =>
      rw [List.filter_cons_of_pos (by simp), List.length_cons]
      rcases h1 hr with h | h | h | h
      · omega
      · omega
      · rw [ite_eq_left (by simpa using h)]; omega
      · subst h; simp only [Option.isNone_none, ite_true]; omega

theorem splits_of_turns {T : List (Turn Span (List Piece) Unit)} : ∀ {C : List (Span × Bool)}, List.Forall₂ (TurnOk Q R k) C T → T.countP Turn.isSplit = (C.filter fun x => !x.2).length := by
  intro C h
  induction h with
  | nil => rfl
  | @cons x t C T h _ ih =>
    rcases h with ⟨h1, rfl⟩ | ⟨h1, v, v', u, u', -, rfl⟩
    · rw [List.countP_cons_of_neg (by simp [Turn.isSplit]), List.filter_cons_of_neg (by simp [h1]), ih]
    · rw [List.countP_cons_of_pos rfl, List.filter_cons_of_pos (by simp [h1]), List.length_cons, ih]

/-- The most tasks that one depth can halve. -/
def cap (H D φ c : ℕ) : ℕ := 3 * H + 2 * D + φ * c

theorem line_step (hR : R.Good D) (hk : k < R.g) (hQ : Q.Good R Note k κ φ D c PG) {N H V d : ℕ} (hN : 2 * cap H D φ c ≤ N) {L : List Span} (I : LInv R k N H V (d + 1) L) :
    ((List.Forall₂ (Fits (LineOk R k) fun _ => appendL) L (lineStepT Q L).val ∧ (lineStepT Q L).val.length ≤ N) ∧ LInv R k N H V d (kids (lineStepT Q L).val)) ∧
      own (lineStepT Q L).val ≤ N ∧ (lineStepT Q L).cost ≤ 30 * ((κ + 1) * (N + H + V + D + c + 1)) + 5 * PG := by
  classical
  -- the screen
  have ord' : Ordered (L.map Span.box) := List.pairwise_map.2 I.ord
  have boxes : ∀ {k'} (_ : ∀ s ∈ L, ∀ j, s.j₀ ≤ j → j ≤ s.j₁ → (R.shape k').Feas s.i j), ∀ b ∈ L.map Span.box, b.In (R.shape k') := fun {k'} hf b hb => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
    refine ⟨⟨le_rfl, (I.mem s hs).exits.2.1⟩, fun p j h => ?_⟩
    unfold Span.box Box.Has at h; dsimp only at h
    obtain rfl : p = s.i := by omega
    exact hf s hs j h.2.1 h.2.2
  obtain ⟨t1, t2, t3⟩ := hQ.screen.test (L.map Span.box) (boxes fun s hs j h1 h2 => (I.mem s hs).feas h1 h2) ord'
  set T := (Q.screen.test (L.map Span.box)).val with hT
  have told : List.Forall₂ (fun s t => TaskOk R k s ∧ Told R k s t) L T := (forall₂_mem (List.forall₂_map_left_iff.1 t1)).imp fun s t h =>
    ⟨I.mem s h.1, fun v hv j h1 h2 => h.2 v hv s.i j ⟨⟨le_rfl, le_rfl⟩, h1, h2⟩⟩
  have hlen : L.length = T.length := told.length_eq
  obtain ⟨r1, r2⟩ := readyT_spec L T hlen
  set C := judged L T with hC
  have cfst : C.map Prod.fst = L := judged_fst hlen
  have cmem := judged_mem told
  set X := C.filter fun x => !x.2 with hXd
  have xsub : X.Sublist C := List.filter_sublist
  have hX : ∀ x ∈ X, TaskOk R k x.1 ∧ x.1.j₀ < x.1.j₁ := fun x hx => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    obtain ⟨h3, t, ⟨h4, h5⟩, h6⟩ := cmem x h1
    exact ⟨h4, (h4.reason hR hk h5 (by rw [← h6]; simpa using h2)).1⟩
  have ordC : C.Pairwise fun x y => x.1.Before y.1 := List.pairwise_map.1 (cfst ▸ I.ord)
  have ordX := ordC.sublist xsub
  -- the services
  have f1 : ∀ s : Span, s.j₀ < s.j₁ → s.j₀ ≤ s.mid ∧ s.mid ≤ s.j₁ := fun s h => by have := s.mid_le h; omega
  have f2 : ∀ s : Span, s.j₀ < s.j₁ → s.j₀ ≤ s.mid + 1 ∧ s.mid + 1 ≤ s.j₁ := fun s h => by have := s.mid_le h; omega
  obtain ⟨p1, p2⟩ := ask_points hR hk hQ hX ordX Span.mid f1
  obtain ⟨p3, p4⟩ := ask_points hR hk hQ hX ordX (fun s => s.mid + 1) f2
  obtain ⟨p5, p6⟩ := ask_frozen hQ hX ordX Span.mid f1
  obtain ⟨p7, p8⟩ := ask_frozen hQ hX ordX (fun s => s.mid + 1) f2
  have trav : ∀ f : Span → ℤ, (traverseL (fun x : Span × Bool => x.1.probeT (f x.1)) X).val = X.map fun x => x.1.probe (f x.1) := fun f => by
    rw [val_traverseL]; exact List.map_congr_left fun x _ => (probeT_spec _ _).1
  have travc : ∀ f : Span → ℤ, (traverseL (fun x : Span × Bool => x.1.probeT (f x.1)) X).cost ≤ (X.map fun x => 4 * x.1.runs.length + 4).sum + X.length + 1 := fun f => by
    rw [cost_traverseL]
    have : (X.map fun x : Span × Bool => (x.1.probeT (f x.1)).cost).sum ≤ (X.map fun x => 4 * x.1.runs.length + 4).sum := List.sum_le_sum fun x _ => (probeT_spec _ _).2
    omega
  obtain ⟨q1, q2⟩ := turnsT_spec (Q := Q) (fun i j hf => (hQ.before i j hf).2) C _ _ _ _ (fun x hx => (cmem x hx).2.elim fun _ h => h.1.1) p1 p3 p5 p7
  set Z := turnsT Q C (Q.points (X.map fun x => x.1.probe x.1.mid)).val (Q.points (X.map fun x => x.1.probe (x.1.mid + 1))).val (Q.frozen (X.map fun x => (x.1.i, x.1.mid))).val (Q.frozen (X.map fun x => (x.1.i, x.1.mid + 1))).val with hZ
  have e1 : (lineStepT Q L).val = Z.val := by
    simp only [lineStepT, val_bind, val_mapL, val_filterL]
    rw [← hT, r1]
    change (turnsT Q C (Q.points (traverseL (fun x : Span × Bool => x.1.probeT x.1.mid) X).val).val (Q.points (traverseL (fun x : Span × Bool => x.1.probeT (x.1.mid + 1)) X).val).val _ _).val = _
    rw [trav Span.mid, trav fun s => s.mid + 1]; rfl
  -- the sums
  have back : ∀ f : Span → ℕ, (X.map fun x => f x.1).sum ≤ (L.map f).sum := fun f => by
    rw [← cfst, List.map_map]; exact sum_sublist (fun x : Span × Bool => f x.1) xsub
  have hXl : X.length ≤ L.length := by rw [← cfst, List.length_map]; exact xsub.length_le
  have runsum : (L.map fun s => s.runs.length).sum ≤ H + L.length := by
    have : (L.map fun s => s.runs.length).sum ≤ (L.map fun s => s.more + 1).sum := List.sum_le_sum fun s _ => by unfold Span.more; omega
    rw [List.sum_map_add] at this
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    have := I.more; omega
  -- how many are halved
  have xcap : X.length ≤ cap H D φ c := by
    have h1 := halved_le (M := R.turn (k + 1)) (told.imp fun s t h hr => (h.1.reason hR hk h.2 hr).2)
    have h2 := (hR.masks (k + 1) hk).nonflat ord' (boxes fun s hs j h1 h2 => hR.feas_next hk ((I.mem s hs).feas h1 h2))
    have := I.more; have := I.cross
    unfold cap
    have h1 : X.length ≤ _ := h1
    omega
  have zlen : Z.val.length = L.length := by rw [← q1.length_eq, ← cfst, List.length_map]
  have q1' : List.Forall₂ (fun s t => ∃ x, (x ∈ C ∧ x.1 = s) ∧ TurnOk Q R k x t) L Z.val := by
    have h : List.Forall₂ (fun (x : Span × Bool) t => ∃ y, (y ∈ C ∧ y.1 = x.1) ∧ TurnOk Q R k y t) C Z.val := (forall₂_mem q1).imp fun x t h => ⟨x, ⟨h.1, rfl⟩, h.2⟩
    rw [← cfst]; exact List.forall₂_map_left_iff.2 h
  -- a halved task
  have half : ∀ s x y g, (∃ z, (z ∈ C ∧ z.1 = s) ∧ TurnOk Q R k z (.split x y g)) → s ∈ L ∧ (TaskOk R k s ∧ s.j₀ < s.j₁) ∧ ∃ v v' u u', Halves R k s v v' u u' ∧ x = s.left v u ∧ y = s.right v' u' := by
    rintro s x y g ⟨z, ⟨hz, rfl⟩, h | ⟨h1, v, v', u, u', h2, h3⟩⟩
    · exact absurd h.2 (by simp)
    · obtain ⟨rfl, rfl, -⟩ := Turn.split.inj h3
      exact ⟨(cmem z hz).1, hX z (List.mem_filter.2 ⟨hz, by simp [h1]⟩), v, v', u, u', h2, rfl, rfl⟩
  have origin : ∀ x y g, Turn.split x y g ∈ Z.val → ∃ s, ∃ z, (z ∈ C ∧ z.1 = s) ∧ TurnOk Q R k z (.split x y g) := fun x y g h =>
    forall₂_right (p := fun t => ∀ x y g, t = Turn.split x y g → ∃ s, ∃ z, (z ∈ C ∧ z.1 = s) ∧ TurnOk Q R k z (.split x y g)) (fun a b h x y g e => ⟨a, e ▸ h⟩) q1' _ h x y g rfl
  have share := fun f h => kids_share (T := Z.val) f h q1'
  rw [e1]
  refine ⟨⟨⟨q1'.imp fun s t h => ?_, zlen.trans_le I.len⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · -- every turn is right
    cases t with
    | done b =>
      obtain ⟨z, ⟨hz, rfl⟩, h | ⟨-, _, _, _, _, -, h⟩⟩ := h
      · obtain ⟨h1, h2⟩ := h
        obtain ⟨-, t, ⟨h4, h5⟩, h6⟩ := cmem z hz
        obtain rfl := Turn.done.inj h2
        have fin := h4.finished hR hk h5 (by rw [← h6]; exact h1)
        refine splits_one h4.exits.2.1 fun j a b => (fin j a b).trans ?_
        rw [(hQ.before _ _ (h4.feas le_rfl h4.exits.2.1)).1]
      · exact absurd h (by simp)
    | split x y g =>
      obtain ⟨-, ⟨-, lt⟩, v, v', u, u', -, rfl, rfl⟩ := half s x y g h
      have := s.mid_le lt
      intro b b' hb hb'
      exact splits_append (m := s.mid) (by omega) (by omega) hb hb'
  · intro z hz
    obtain ⟨x, y, g, h1, h2⟩ := mem_kids hz
    obtain ⟨s, h⟩ := origin x y g h1
    obtain ⟨-, ⟨h3, lt⟩, v, v', u, u', h4, rfl, rfl⟩ := half s x y g h
    have := h4.parts hR hk h3 lt
    rcases h2 with rfl | rfl
    exacts [this.1, this.2]
  · intro z hz
    obtain ⟨x, y, g, h1, h2⟩ := mem_kids hz
    obtain ⟨s, h⟩ := origin x y g h1
    obtain ⟨hs, ⟨h3, lt⟩, v, v', u, u', h4, rfl, rfl⟩ := half s x y g h
    have := halve lt (I.short s hs)
    rcases h2 with rfl | rfl
    exacts [this.1, this.2]
  · refine kids_pairwise (L := L) I.ord (q1'.imp fun s t h x y g e => ?_)
    subst e
    obtain ⟨-, ⟨h3, lt⟩, v, v', u, u', h4, rfl, rfl⟩ := half s x y g h
    have := s.mid_le lt
    unfold Span.Before Span.box Span.left Span.right
    refine ⟨⟨le_rfl, by dsimp only; omega⟩, fun z hz => ?_, fun z hz => ?_⟩ <;> dsimp only at hz ⊢ <;> omega
  · rw [kids_length, splits_of_turns q1]
    have : X.length ≤ cap H D φ c := xcap
    exact (Nat.mul_le_mul_left 2 this).trans hN
  · exact (share Span.more fun s x y g h => by obtain ⟨-, ⟨h3, lt⟩, v, v', u, u', h4, rfl, rfl⟩ := half s x y g h; exact (h4.numbers hR hk h3 lt).1).trans I.more
  · exact (share Span.cross fun s x y g h => by obtain ⟨-, ⟨h3, lt⟩, v, v', u, u', h4, rfl, rfl⟩ := half s x y g h; exact (h4.numbers hR hk h3 lt).2.1).trans I.cross
  · exact (share (R.wander k) fun s x y g h => by obtain ⟨-, ⟨h3, lt⟩, v, v', u, u', h4, rfl, rfl⟩ := half s x y g h; exact (h4.numbers hR hk h3 lt).2.2).trans I.wander
  · refine (own_le_length _ 1 fun t ht b hb => ?_).trans (by rw [one_mul, zlen]; exact I.len)
    refine forall₂_right (p := fun t => ∀ b, t = Turn.done b → b.length ≤ 1) (fun x t h b e => ?_) q1 t ht b hb
    subst e
    rcases h with ⟨-, h⟩ | ⟨-, _, _, _, _, -, h⟩
    · rw [Turn.done.inj h]; exact le_rfl
    · exact absurd h (by simp)
  · -- the price
    have e2 : (lineStepT Q L).cost = (L.length + 1) + ((Q.screen.test (L.map Span.box)).cost + ((L.length + 1) + ((C.length + 1) + ((traverseL (fun x : Span × Bool => x.1.probeT x.1.mid) X).cost + ((Q.points (X.map fun x => x.1.probe x.1.mid)).cost +
        ((traverseL (fun x : Span × Bool => x.1.probeT (x.1.mid + 1)) X).cost + ((Q.points (X.map fun x => x.1.probe (x.1.mid + 1))).cost + ((X.length + 1) + ((Q.frozen (X.map fun x => (x.1.i, x.1.mid))).cost + ((X.length + 1) +
        ((Q.frozen (X.map fun x => (x.1.i, x.1.mid + 1))).cost + Z.cost))))))))))) := by
      simp only [lineStepT, cost_bind, val_bind, val_mapL, val_filterL, cost_mapL, cost_filterL]
      rw [← hT, r1, r2]
      change _ + (_ + (_ + ((C.length + 1) + ((traverseL (fun x : Span × Bool => x.1.probeT x.1.mid) X).cost + ((Q.points (traverseL (fun x : Span × Bool => x.1.probeT x.1.mid) X).val).cost + ((traverseL (fun x : Span × Bool => x.1.probeT (x.1.mid + 1)) X).cost +
        ((Q.points (traverseL (fun x : Span × Bool => x.1.probeT (x.1.mid + 1)) X).val).cost + ((X.length + 1) + ((Q.frozen (X.map fun x => (x.1.i, x.1.mid))).cost + ((X.length + 1) + ((Q.frozen (X.map fun x => (x.1.i, x.1.mid + 1))).cost +
        (turnsT Q C (Q.points (traverseL (fun x : Span × Bool => x.1.probeT x.1.mid) X).val).val (Q.points (traverseL (fun x : Span × Bool => x.1.probeT (x.1.mid + 1)) X).val).val _ _).cost))))))))))) = _
      rw [trav Span.mid, trav fun s => s.mid + 1]; rfl
    have c1 := travc Span.mid
    have c2 := travc fun s => s.mid + 1
    have clen : C.length = L.length := by rw [← cfst, List.length_map]
    have s1 : (X.map fun x => 4 * x.1.runs.length + 4).sum ≤ 4 * (H + L.length) + 4 * L.length := by
      refine (back fun s => 4 * s.runs.length + 4).trans ?_
      rw [List.sum_map_add, List.sum_map_mul_left]
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]; omega
    have s2 : (X.map fun x => x.1.runs.length + R.wander k x.1).sum ≤ H + L.length + V := by
      refine (back fun s => s.runs.length + R.wander k s).trans ?_
      rw [List.sum_map_add]; have := I.wander; have : (L.map (R.wander k)).sum = (L.map fun s => R.wander k s).sum := rfl; omega
    have s3 : (C.map fun x => κ + 2 * x.1.runs.length + 3).sum ≤ κ * L.length + 2 * (H + L.length) + 3 * L.length := by
      have : (C.map fun x => κ + 2 * x.1.runs.length + 3).sum = (L.map fun s => κ + 2 * s.runs.length + 3).sum := by rw [← cfst, List.map_map]; rfl
      rw [this, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left]
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      have := Nat.mul_comm κ L.length; omega
    rw [List.length_map] at t3
    have hl := I.len
    set B := N + H + V + D + c + 1 with hB
    have k1 : κ * (L.length + 1) ≤ κ * B := Nat.mul_le_mul_left _ (by omega)
    have k2 : κ * c ≤ κ * B := Nat.mul_le_mul_left _ (by omega)
    have k3 : κ * (X.length + (X.map fun x => x.1.runs.length + R.wander k x.1).sum + D + c + 1) ≤ κ * (2 * B) := Nat.mul_le_mul_left _ (by omega)
    have k4 : κ * (X.length + c + 1) ≤ κ * B := Nat.mul_le_mul_left _ (by omega)
    have k5 : κ * L.length ≤ κ * B := Nat.mul_le_mul_left _ (by omega)
    have k6 : κ * (2 * B) = 2 * (κ * B) := by ring
    have k7 : 30 * ((κ + 1) * B) = 30 * (κ * B) + 30 * B := by ring
    rw [e2, k7]
    omega

end RangeLIS.Curve.Pass
