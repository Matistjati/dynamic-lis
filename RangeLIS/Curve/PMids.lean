import RangeLIS.Curve.PPath

/-!
# The small programs of one passage, name by name

**Paper:** `lem:row`.

`MidOk k m x`: the name `x` is at the cut `k` and has `m` groups to go.  `Set`: moreover it has begun if it can.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {ν : Type} [Inhabited ν] {R : Row} {Note : ℕ → ℤ → ℤ → ν → Prop} {k m D : ℕ}

/-- The prescribed interval `t` cuts further on. -/
def Mid.at (x : Mid) (t : ℕ) : ℤ × ℤ := x.cuts.getD t (0, 0)

theorem headD_getD {α : Type} (l : List α) (a : α) : l.headD a = l.getD 0 a := by cases l <;> rfl
theorem tail_getD {α : Type} (l : List α) (a : α) (t : ℕ) : l.tail.getD t a = l.getD (t + 1) a := by cases l <;> simp

theorem Mid.here_eq (x : Mid) : x.here = x.at 0 := headD_getD _ _
theorem Mid.there_eq (x : Mid) : x.there = x.at 1 := by unfold Mid.there Mid.at; rw [headD_getD, tail_getD]

structure MidOk (R : Row) (k m : ℕ) (x : Mid) : Prop where
  name : R.a R.g ≤ x.i ∧ x.i ≤ R.n₁
  clip : x.l = R.l x.i
  inside : ∀ t ≤ m, R.l x.i ≤ (x.at t).1 ∧ (x.at t).1 ≤ (x.at t).2 ∧ (x.at t).2 ≤ R.e
  steps : ∀ t < m, R.a (k + t) ≤ x.i → ∀ j s, (x.at (t + 1)).1 ≤ j → j ≤ (x.at (t + 1)).2 → R.From (k + t) x.i j s → (x.at t).1 ≤ s ∧ s ≤ (x.at t).2
  runs : ∀ P, x.runs = some P → R.a k ≤ x.i ∧ Runs (R.turn k x.i) (x.at 0).1 (x.at 0).2 P
  waits : x.runs = none → ∀ k' < k, x.i < R.a k'

def Mid.Before (x y : Mid) : Prop := x.i ≤ y.i ∧ ∀ t, (x.at t).2 ≤ (y.at t).1

/-- At the cut `k` after `beginT`. -/
structure SetOk (R : Row) (k m : ℕ) (x : Mid) : Prop where
  ok : MidOk R k m x
  begun : x.runs = none → x.i < R.a k

theorem SetOk.some {x : Mid} (h : SetOk R k m x) : x.runs.isSome = true ↔ R.a k ≤ x.i := by
  cases e : x.runs with
  | none => have := h.begun e; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  | some P => simp only [Option.isSome_some, true_iff]; exact (h.ok.runs P e).1

/-- What `beginT` and `stepT` keep. -/
structure Same (R : Row) (k m s : ℕ) (x y : Mid) : Prop where
  name : y.i = x.i
  cuts : ∀ t, y.at t = x.at (t + s)
  ok : MidOk R k m y

/-! ### The initial solver, with a price of its own -/

/-- The services of a row, when a call of the initial solver at the cut `k` costs `κ₀` for each request and `V k` for the visit, for lists of at most `N` requests.  (`Crew.Good` is the case `κ₀ = κ`, `V k = κ (D + 1) + P₀ k`; P5 needs the general one, because `κ₀` is there the price of a whole starting tree.) -/
structure Crew.Fine (C : Crew ν) (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ κ₀ φ D N : ℕ) (c P V : ℕ → ℕ) : Prop where
  ends : C.d = R.d ∧ C.e = R.e
  first : ∀ k ≤ R.g, C.first k = R.a k
  init : ∀ k ≤ R.g, ∀ L : List (ℤ × ℤ × ℤ), L.length ≤ N → L.Pairwise (fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1) → (∀ q ∈ L, R.Starts k q.1 ∧ R.l q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ R.e) →
    List.Forall₂ (fun q A => Runs (R.turn k q.1) q.2.1 q.2.2 A) L (C.init k L).val ∧ (C.init k L).cost ≤ κ₀ * L.length + V k
  desk : ∀ k < R.g, (C.desk k).Good R (Note k) k κ φ D (c k) (P k)

theorem Crew.Good.fine {C : Crew ν} {κ φ : ℕ} {c P P₀ : ℕ → ℕ} (h : C.Good R Note κ φ D c P P₀) (N : ℕ) : C.Fine R Note κ κ φ D N c P fun k => κ * (D + 1) + P₀ k :=
  ⟨h.ends, h.first, fun k hk L _ h1 h2 => ⟨(h.init k hk L h1 h2).1, (h.init k hk L h1 h2).2.trans (le_of_eq (by ring))⟩, h.desk⟩

/-- The names that have not begun. -/
def waiting (M : List Mid) : ℕ := M.countP fun x => x.runs.isNone

/-! ### `beginT` -/

theorem waiting_cons (x : Mid) (M : List Mid) : waiting (x :: M) = waiting M + if x.runs.isNone then 1 else 0 := List.countP_cons

theorem fillT_waiting (a : ℤ) : ∀ (M : List Mid) (A : List (List Piece)), (M.filter fun x => decide (a ≤ x.i) && x.runs.isNone).length + waiting (fillT a M A).val = waiting M
  | [], A => by simp [fillT, waiting]
  | x :: M, A => by
    rw [waiting_cons]
    by_cases c : a ≤ x.i ∧ x.runs.isNone
    · have := fillT_waiting a M A.tail
      rw [List.filter_cons_of_pos (by simpa using c)]
      simp only [fillT, val_bind, ite_eq_left c, val_pure, waiting_cons, Option.isNone_some, List.length_cons]
      rw [c.2]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
    · have := fillT_waiting a M A
      rw [List.filter_cons_of_neg (by simpa using c)]
      simp only [fillT, val_bind, ite_eq_right c, val_pure, waiting_cons]
      omega

theorem stepT_waiting : ∀ (M : List Mid) (N : List (List Piece)), waiting (stepT M N).val = waiting M
  | [], N => by simp [stepT, waiting]
  | x :: M, N => by
    rw [waiting_cons]
    cases e : x.runs with
    | some P =>
      have := stepT_waiting M N.tail
      simp only [stepT, val_bind, e, Option.isSome_some, ite_true, val_pure, waiting_cons, Option.isNone_some, this]
    | none =>
      have := stepT_waiting M N
      simp only [stepT, val_bind, e, Option.isSome_none, Bool.false_eq_true, ite_false, val_pure, waiting_cons, this]

theorem fillT_spec {a : ℤ} : ∀ (M : List Mid) (A : List (List Piece)), List.Forall₂ (fun (x : Mid) P => Runs (R.turn k x.i) (x.at 0).1 (x.at 0).2 P) (M.filter fun x => decide (a ≤ x.i) && x.runs.isNone) A →
    List.Forall₂ (fun x y => (y.i = x.i ∧ y.l = x.l ∧ y.cuts = x.cuts) ∧ ((a ≤ x.i ∧ ∃ P, y.runs = some P ∧ Runs (R.turn k x.i) (x.at 0).1 (x.at 0).2 P) ∨ (x.runs = none → x.i < a) ∧ y.runs = x.runs)) M (fillT a M A).val ∧ (fillT a M A).cost = M.length + 1
  | [], A, _ => ⟨.nil, rfl⟩
  | x :: M, A, h => by
    by_cases c : a ≤ x.i ∧ x.runs.isNone
    · rw [List.filter_cons_of_pos (by simpa using c)] at h
      obtain _ | ⟨h1, h2⟩ := h
      obtain ⟨g1, g2⟩ := fillT_spec M _ h2
      simp only [fillT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, ite_eq_left c, val_pure, cost_pure, List.tail_cons, List.headD_cons, g2, List.length_cons]
      exact ⟨.cons ⟨⟨rfl, rfl, rfl⟩, Or.inl ⟨c.1, _, rfl, h1⟩⟩ g1, by omega⟩
    · rw [List.filter_cons_of_neg (by simpa using c)] at h
      obtain ⟨g1, g2⟩ := fillT_spec M A h
      simp only [fillT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, ite_eq_right c, val_pure, cost_pure, g2, List.length_cons]
      refine ⟨.cons ⟨⟨rfl, rfl, rfl⟩, Or.inr ⟨fun e => ?_, rfl⟩⟩ g1, by omega⟩
      by_contra q
      exact c ⟨not_lt.1 q, by rw [e]; rfl⟩

theorem beginT_spec {C : Crew ν} {κ κ₀ φ N₀ : ℕ} {c PG V : ℕ → ℕ} (hC : C.Fine R Note κ κ₀ φ D N₀ c PG V) (hk : k ≤ R.g) {M : List Mid} (hN₀ : M.length ≤ N₀) (hM : ∀ x ∈ M, MidOk R k m x) (ord : M.Pairwise Mid.Before) :
    List.Forall₂ (fun x y => Same R k m 0 x y ∧ SetOk R k m y) M (beginT C k M).val ∧ ∃ b, b + waiting (beginT C k M).val = waiting M ∧ (beginT C k M).cost ≤ κ₀ * b + V k + 3 * (M.length + 1) := by
  set N := M.filter fun x => decide (C.first k ≤ x.i) && x.runs.isNone with hN
  have Nl : N.length ≤ M.length := List.length_filter_le _ _
  have Nm : ∀ x ∈ N, x ∈ M ∧ R.a k ≤ x.i ∧ x.runs = none := fun x hx => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h2
    exact ⟨h1, hC.first k hk ▸ h2.1, h2.2⟩
  obtain ⟨i1, i2⟩ := hC.init k hk (N.map fun x => (x.i, x.here.1, x.here.2)) (by rw [List.length_map]; omega) (List.pairwise_map.2 ((ord.filter _).imp fun {x y} h => ⟨h.1, by rw [x.here_eq, y.here_eq]; exact h.2 0⟩)) (fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨h1, h2, h3⟩ := Nm x hx
    have h := hM x h1
    rw [x.here_eq]
    exact ⟨⟨⟨h2, h.name.2⟩, h.waits h3⟩, h.inside 0 (Nat.zero_le _)⟩)
  have i1' : List.Forall₂ (fun (x : Mid) P => Runs (R.turn k x.i) (x.at 0).1 (x.at 0).2 P) N (C.init k (N.map fun x => (x.i, x.here.1, x.here.2))).val :=
    (List.forall₂_map_left_iff.1 i1).imp fun x P h => by dsimp only at h; rwa [x.here_eq] at h
  obtain ⟨f1, f2⟩ := fillT_spec (a := C.first k) M _ i1'
  constructor
  · refine (forall₂_mem f1).imp fun x y h => ?_
    obtain ⟨hx, ⟨e1, e2, e3⟩, h⟩ := h
    have h0 := hM x hx
    have eat : ∀ t, y.at t = x.at t := fun t => by unfold Mid.at; rw [e3]
    rw [hC.first k hk] at h
    have ok : MidOk R k m y := by
      refine ⟨by rw [e1]; exact h0.name, by rw [e1, e2]; exact h0.clip, fun t ht => by rw [e1, eat]; exact h0.inside t ht, fun t ht => by rw [e1, eat, eat]; exact h0.steps t ht, fun P hP => ?_, fun hn => ?_⟩
      · rw [e1, eat]
        rcases h with ⟨h1, P', h2, h3⟩ | ⟨-, h2⟩
        · rw [hP] at h2; obtain rfl := Option.some.inj h2; exact ⟨h1, h3⟩
        · exact h0.runs P (h2 ▸ hP)
      · rw [e1]
        rcases h with ⟨h1, P', h2, h3⟩ | ⟨-, h2⟩
        · rw [hn] at h2; exact absurd h2 (by simp)
        · exact h0.waits (h2 ▸ hn)
    refine ⟨⟨e1, eat, ok⟩, ok, fun hn => ?_⟩
    rw [e1]
    rcases h with ⟨h1, P', h2, h3⟩ | ⟨h1, h2⟩
    · rw [hn] at h2; exact absurd h2 (by simp)
    · exact h1 (h2 ▸ hn)
  · refine ⟨N.length, fillT_waiting _ _ _, ?_⟩
    have e : (beginT C k M).cost = (M.length + 1) + ((N.length + 1) + ((C.init k (N.map fun x => (x.i, x.here.1, x.here.2))).cost + (fillT (C.first k) M (C.init k (N.map fun x => (x.i, x.here.1, x.here.2))).val).cost)) := by
      simp only [beginT, cost_bind, val_filterL, cost_filterL, val_mapL, cost_mapL]; rfl
    rw [List.length_map] at i2
    rw [e, f2]; omega

/-! ### `stepT` -/

theorem stepT_spec : ∀ (M : List Mid) (N : List (List Piece)), (∀ x ∈ M, SetOk R k (m + 1) x) → (R.a (k + 1) ≤ R.a k) →
    List.Forall₂ (fun (x : Mid) P => Runs (R.turn (k + 1) x.i) (x.at 1).1 (x.at 1).2 P) (M.filter fun x => x.runs.isSome) N →
    List.Forall₂ (fun x y => Same R (k + 1) m 1 x y) M (stepT M N).val ∧ (stepT M N).cost = M.length + 1
  | [], N, _, _, _ => ⟨.nil, rfl⟩
  | x :: M, N, hM, hk, h => by
    have h0 := hM x List.mem_cons_self
    have rest := fun N => stepT_spec M N (fun y hy => hM y (List.mem_cons_of_mem _ hy)) hk
    have base : ∀ r : Option (List Piece), (∀ P, r = some P → R.a (k + 1) ≤ x.i ∧ Runs (R.turn (k + 1) x.i) (x.at 1).1 (x.at 1).2 P) → (r = none → ∀ k' < k + 1, x.i < R.a k') → Same R (k + 1) m 1 x ⟨x.i, x.l, x.cuts.tail, r⟩ := fun r h1 h2 => by
      have eat : ∀ t, Mid.at ⟨x.i, x.l, x.cuts.tail, r⟩ t = x.at (t + 1) := fun t => tail_getD _ _ _
      refine ⟨rfl, eat, h0.ok.name, h0.ok.clip, fun t ht => by rw [eat]; exact h0.ok.inside (t + 1) (by omega), fun t ht c => ?_, fun P hP => by rw [eat]; exact h1 P hP, h2⟩
      rw [eat, eat]
      rw [show k + 1 + t = k + (t + 1) by omega] at c ⊢
      exact h0.ok.steps (t + 1) (by omega) c
    by_cases c : x.runs.isSome
    · rw [List.filter_cons_of_pos (by simpa using c)] at h
      obtain _ | ⟨h1, h2⟩ := h
      obtain ⟨g1, g2⟩ := rest _ h2
      simp only [stepT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, ite_eq_left c, val_pure, cost_pure, List.tail_cons, List.headD_cons, g2, List.length_cons]
      refine ⟨.cons (base _ (fun P hP => ?_) (by simp)) g1, by omega⟩
      obtain rfl := Option.some.inj hP
      exact ⟨hk.trans (h0.some.1 c), h1⟩
    · rw [List.filter_cons_of_neg (by simpa using c)] at h
      obtain ⟨g1, g2⟩ := rest N h
      simp only [stepT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, ite_eq_right c, val_pure, cost_pure, g2, List.length_cons]
      have c' : x.runs = none := by simpa using c
      refine ⟨.cons (base _ (by simp) fun _ k' hk' => ?_) g1, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with q | rfl
      · exact h0.ok.waits c' k' q
      · exact h0.begun c'

/-! ### The way back -/

/-- The notes of the rest of a path. -/
structure Row.NTail (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (k m : ℕ) (i : ℤ) (p : List ℤ) (N : List ν) : Prop where
  length : N.length = m
  right : ∀ t < m, R.a (k + t) ≤ i → Note (k + t) (p.getD t 0) (p.getD (t + 1) 0) (N.getD t default)

theorem Row.NTail.cons {i x : ℤ} {p : List ℤ} {N : List ν} {n : ν} (h : R.NTail Note (k + 1) m i p N) (h1 : R.a k ≤ i → Note k x (p.getD 0 0) n) : R.NTail Note k (m + 1) i (x :: p) (n :: N) := by
  refine ⟨by rw [List.length_cons, h.length], fun t ht c => ?_⟩
  match t with
  | 0 => exact h1 c
  | t + 1 => rw [show k + (t + 1) = k + 1 + t by omega] at c ⊢; exact h.right t (by omega) c

/-- What a passage returns for a name, `J` its interval at the last cut. -/
structure WayOk (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (k m : ℕ) (i : ℤ) (J : ℤ × ℤ) (w : Way ν) : Prop where
  runs : Runs (R.turn (k + m) i) J.1 J.2 w.runs
  low : R.Tail k m i J.1 w.low
  high : R.Tail k m i J.2 w.high
  lowN : R.NTail Note k m i w.low w.lowN
  highN : R.NTail Note k m i w.high w.highN

/-- A prescribed interval has the least path of each of its exits. -/
theorem MidOk.path {x : Mid} (hR : R.Good D) (hg : k + (m + 1) = R.g) (h : MidOk R k (m + 1) x) {j : ℤ} {p : List ℤ} (hp : R.Tail (k + 1) m x.i j p) (hj : (x.at (m + 1)).1 ≤ j ∧ j ≤ (x.at (m + 1)).2) :
    ∀ t ≤ m, R.a (k + 1 + t) ≤ x.i → (x.at (t + 1)).1 ≤ p.getD t 0 ∧ p.getD t 0 ≤ (x.at (t + 1)).2 := by
  refine downward m (fun _ => by rw [hp.last]; exact hj) fun t ht ih c => ?_
  have q := ih ((hR.names (k + 1 + t) (by omega)).trans c)
  have b := hp.back t ht c
  rw [show k + 1 + t = k + (t + 1) by omega] at b c
  exact h.steps (t + 1) (by omega) c _ _ q.1 q.2 b

theorem backAskT_spec (up : Bool) : ∀ (M : List Mid) (W : List (Way ν)), M.length = W.length →
    (backAskT up M W).val = ((M.zip W).filter fun z => z.1.runs.isSome).map (fun z => (⟨z.1.i, (if up then z.2.high else z.2.low).getD 0 0, (z.1.at 0).1, (z.1.at 0).2, z.1.runs.getD []⟩ : Probe)) ∧ (backAskT up M W).cost = M.length + 1
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: M, w :: W, h => by
    obtain ⟨h1, h2⟩ := backAskT_spec up M W (by simpa using h)
    cases e : x.runs with
    | none =>
      rw [List.zip_cons_cons, List.filter_cons_of_neg (by simp [e]), ← h1]
      simp only [backAskT, val_bind, cost_bind, cost_tick, h2, e, val_pure, cost_pure, List.length_cons]
      exact ⟨trivial, by omega⟩
    | some P =>
      rw [List.zip_cons_cons, List.filter_cons_of_pos (by simp [e]), List.map_cons, ← h1]
      simp only [backAskT, val_bind, cost_bind, cost_tick, h2, e, val_pure, cost_pure, List.length_cons, headD_getD, Mid.here_eq, Option.getD_some]
      exact ⟨trivial, by omega⟩

theorem backT_spec : ∀ (M : List Mid) (W : List (Way ν)) (V V' : List (Hit ν)), (∀ x ∈ M, SetOk R k (m + 1) x) → List.Forall₂ (fun (x : Mid) w => WayOk R Note (k + 1) m x.i (x.at (m + 1)) w) M W →
    List.Forall₂ (fun (z : Mid × Way ν) a => R.From k z.1.i (z.2.low.getD 0 0) a.site ∧ Note k a.site (z.2.low.getD 0 0) a.note) ((M.zip W).filter fun z => z.1.runs.isSome) V →
    List.Forall₂ (fun (z : Mid × Way ν) a => R.From k z.1.i (z.2.high.getD 0 0) a.site ∧ Note k a.site (z.2.high.getD 0 0) a.note) ((M.zip W).filter fun z => z.1.runs.isSome) V' →
    List.Forall₂ (fun (x : Mid) w => WayOk R Note k (m + 1) x.i (x.at (m + 1)) w) M (backT M W V V').val ∧ (backT M W V V').cost = M.length + 1
  | [], _, _, _, _, .nil, _, _ => ⟨.nil, rfl⟩
  | x :: M, w :: W, V, V', hM, .cons a b, h1, h2 => by
    have h0 := hM x List.mem_cons_self
    have rest := fun V V' => backT_spec M W V V' (fun y hy => hM y (List.mem_cons_of_mem _ hy)) b
    have er : Runs (R.turn (k + (m + 1)) x.i) (x.at (m + 1)).1 (x.at (m + 1)).2 w.runs := by rw [show k + (m + 1) = k + 1 + m by omega]; exact a.runs
    by_cases c : x.runs.isSome
    · rw [List.zip_cons_cons, List.filter_cons_of_pos (by simpa using c)] at h1 h2
      obtain _ | ⟨v1, h1⟩ := h1
      obtain _ | ⟨v2, h2⟩ := h2
      obtain ⟨g1, g2⟩ := rest _ _ h1 h2
      have c' := h0.some.1 c
      simp only [backT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, ite_eq_left c, val_pure, cost_pure, List.tail_cons, List.headD_cons, g2, List.length_cons]
      refine ⟨.cons ⟨er, a.low.cons (fun _ => v1.1) (fun q => absurd c' (not_le.2 q)), a.high.cons (fun _ => v2.1) (fun q => absurd c' (not_le.2 q)), a.lowN.cons fun _ => v1.2, a.highN.cons fun _ => v2.2⟩ g1, by omega⟩
    · rw [List.zip_cons_cons, List.filter_cons_of_neg (by simpa using c)] at h1 h2
      obtain ⟨g1, g2⟩ := rest _ _ h1 h2
      have c' : x.i < R.a k := h0.begun (by simpa using c)
      simp only [backT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, ite_eq_right c, val_pure, cost_pure, g2, List.length_cons]
      refine ⟨.cons ⟨er, a.low.cons (fun q => absurd c' (not_lt.2 q)) (fun _ => h0.ok.clip), a.high.cons (fun q => absurd c' (not_lt.2 q)) (fun _ => h0.ok.clip), a.lowN.cons fun q => absurd c' (not_lt.2 q), a.highN.cons fun q => absurd c' (not_lt.2 q)⟩ g1, by omega⟩

end RangeLIS.Curve.Pass
