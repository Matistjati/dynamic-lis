import RangeLIS.Curve.PRuns

/-!
# One depth of `lineT`, task by task

**Paper:** `lem:frozen`, `lem:group-line`.

`TaskOk`: what is known of a task.  `TurnOk`: what becomes of it.  `turnsT_spec`: the program does this.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First)

variable {ν : Type} {R : Row} {Note : ℤ → ℤ → ν → Prop} {k κ φ D c PG : ℕ} {Q : Desk ν}

/-- What is known of a task. -/
structure TaskOk (R : Row) (k : ℕ) (s : Span) : Prop where
  name : R.a k ≤ s.i ∧ s.i ≤ R.n₁
  exits : R.l s.i ≤ s.j₀ ∧ s.j₀ ≤ s.j₁ ∧ s.j₁ ≤ R.e
  true₀ : R.At k true s.i s.j₀ s.s₀
  true₁ : R.At k true s.i s.j₁ s.s₁
  ice₀ : R.At k false s.i s.j₀ s.h₀
  ice₁ : R.At k false s.i s.j₁ s.h₁
  runs : Meets (R.turn k s.i) s.s₀.2 s.s₁.2 s.runs

theorem TaskOk.feas {s : Span} (h : TaskOk R k s) {j : ℤ} (h1 : s.j₀ ≤ j) (h2 : j ≤ s.j₁) : (R.shape k).Feas s.i j :=
  feas_iff.2 ⟨h.name, h.exits.1.trans h1, h2.trans h.exits.2.2⟩

theorem Span.mid_le (s : Span) (h : s.j₀ < s.j₁) : s.j₀ ≤ s.mid ∧ s.mid + 1 ≤ s.j₁ := by unfold Span.mid; omega

/-- The parts of a task, from the values and winners at the two places in the middle. -/
def Span.left (s : Span) (v u : ℤ × ℤ) : Span := ⟨s.i, s.j₀, s.mid, s.s₀, v, s.h₀, u, meet s.s₀.2 v.2 s.runs⟩
def Span.right (s : Span) (v u : ℤ × ℤ) : Span := ⟨s.i, s.mid + 1, s.j₁, v, s.s₁, u, s.h₁, meet v.2 s.s₁.2 s.runs⟩

/-- The answers in the middle are right. -/
structure Halves (R : Row) (k : ℕ) (s : Span) (v v' u u' : ℤ × ℤ) : Prop where
  true₀ : R.At k true s.i s.mid v
  true₁ : R.At k true s.i (s.mid + 1) v'
  ice₀ : R.At k false s.i s.mid u
  ice₁ : R.At k false s.i (s.mid + 1) u'

theorem Halves.order (hR : R.Good D) (hk : k < R.g) {s : Span} {v v' u u' : ℤ × ℤ} (h : TaskOk R k s) (hs : s.j₀ < s.j₁) (H : Halves R k s v v' u u') :
    (s.s₀.2 ≤ v.2 ∧ v.2 ≤ v'.2 ∧ v'.2 ≤ s.s₁.2) ∧ s.h₀.2 ≤ u.2 ∧ u.2 ≤ u'.2 ∧ u'.2 ≤ s.h₁.2 := by
  obtain ⟨m1, m2⟩ := s.mid_le hs
  have f0 := h.feas le_rfl hs.le
  have f1 := h.feas m1 (by omega)
  have f2 := h.feas (j := s.mid + 1) (by omega) m2
  have f3 := h.feas hs.le le_rfl
  exact ⟨⟨hR.at_mono hk f0 f1 le_rfl m1 h.true₀ H.true₀, hR.at_mono hk f1 f2 le_rfl (by omega) H.true₀ H.true₁, hR.at_mono hk f2 f3 le_rfl m2 H.true₁ h.true₁⟩,
    hR.at_mono hk f0 f1 le_rfl m1 h.ice₀ H.ice₀, hR.at_mono hk f1 f2 le_rfl (by omega) H.ice₀ H.ice₁, hR.at_mono hk f2 f3 le_rfl m2 H.ice₁ h.ice₁⟩

theorem Halves.parts (hR : R.Good D) (hk : k < R.g) {s : Span} {v v' u u' : ℤ × ℤ} (h : TaskOk R k s) (hs : s.j₀ < s.j₁) (H : Halves R k s v v' u u') :
    TaskOk R k (s.left v u) ∧ TaskOk R k (s.right v' u') := by
  obtain ⟨m1, m2⟩ := s.mid_le hs
  obtain ⟨⟨o1, o2, o3⟩, -⟩ := H.order hR hk h hs
  have e := h.exits
  exact ⟨⟨h.name, ⟨e.1, m1, by show s.mid ≤ R.e; omega⟩, h.true₀, H.true₀, h.ice₀, H.ice₀, h.runs.sub le_rfl o1 (o2.trans o3)⟩,
    ⟨h.name, ⟨by show R.l s.i ≤ s.mid + 1; omega, m2, e.2.2⟩, H.true₁, h.true₁, H.ice₁, h.ice₁, h.runs.sub (o1.trans o2) o3 le_rfl⟩⟩

/-! ### The three numbers of a task -/

def Span.more (s : Span) : ℕ := s.runs.length - 1
def Span.cross (s : Span) : ℕ := crossN s.h₀.2 s.h₁.2 s.runs
def Row.wander (R : Row) (k : ℕ) (s : Span) : ℕ := vary (R.turn k s.i) s.s₀.2 s.s₁.2

theorem Halves.numbers (hR : R.Good D) (hk : k < R.g) {s : Span} {v v' u u' : ℤ × ℤ} (h : TaskOk R k s) (hs : s.j₀ < s.j₁) (H : Halves R k s v v' u u') :
    (s.left v u).more + (s.right v' u').more ≤ s.more ∧ (s.left v u).cross + (s.right v' u').cross ≤ s.cross ∧ R.wander k (s.left v u) + R.wander k (s.right v' u') ≤ R.wander k s := by
  obtain ⟨⟨o1, o2, o3⟩, p1, p2, p3⟩ := H.order hR hk h hs
  refine ⟨h.runs.meet_split o1 o2 o3, cross_split _ p1 p2 p3, ?_⟩
  have e1 := vary_add (g := R.turn k s.i) o1 (o2.trans o3)
  have e2 := vary_add (g := R.turn k s.i) o2 o3
  show vary (R.turn k s.i) s.s₀.2 v.2 + vary (R.turn k s.i) v'.2 s.s₁.2 ≤ vary (R.turn k s.i) s.s₀.2 s.s₁.2
  omega

/-! ### The requests of a depth -/

/-- The request at the exit `j`. -/
def Span.probe (s : Span) (j : ℤ) : Probe := ⟨s.i, j, s.s₀.2, s.s₁.2, cutHigh s.s₀.2 (cutLow s.s₁.2 s.runs)⟩

theorem probeT_spec (s : Span) (j : ℤ) : (s.probeT j).val = s.probe j ∧ (s.probeT j).cost ≤ 4 * s.runs.length + 4 := by
  obtain ⟨h1, h2⟩ := cutLowT_spec s.s₁.2 s.runs
  obtain ⟨h3, h4⟩ := cutHighT_spec s.s₀.2 (cutLow s.s₁.2 s.runs)
  have h5 := cutLow_length s.s₁.2 s.runs
  refine ⟨by simp only [Span.probeT, val_bind, val_pure, h1, h3]; rfl, ?_⟩
  simp only [Span.probeT, cost_bind, cost_pure, h1]; omega

/-- A value and least winner from a service. -/
theorem hit_true (hR : R.Good D) (hk : k < R.g) {i j : ℤ} (hf : (R.shape k).Feas i j) {a : Hit ν} (h : a.val = R.F (k + 1) true i j ∧ R.From k i j a.site) : R.At k true i j a.pair :=
  ⟨h.1.trans (hR.next k hk true i j hf), h.2⟩

theorem hit_ice {i j : ℤ} {a : Hit ν} (h : a.val = R.Ice k i j ∧ First (R.l i) j (R.iceGoal k i j) a.site) : R.At k false i j a.pair := h

theorem TaskOk.asked (hR : R.Good D) (hk : k < R.g) {s : Span} (h : TaskOk R k s) {j : ℤ} (h1 : s.j₀ ≤ j) (h2 : j ≤ s.j₁) : R.Asked k (s.probe j) := by
  have f := h.feas h1 h2
  have o := hR.at_mono hk (h.feas le_rfl h.exits.2.1) (h.feas h.exits.2.1 le_rfl) le_rfl h.exits.2.1 h.true₀ h.true₁
  refine ⟨f, ⟨h.true₀.2.1.1.1, o, h.true₁.2.1.1.2.trans h.exits.2.2⟩, fun x hx => ?_, h.runs.cut o⟩
  exact ⟨hR.win_mono hk true (h.feas le_rfl h.exits.2.1) f le_rfl h1 h.true₀.2 hx, hR.win_mono hk true f (h.feas h.exits.2.1 le_rfl) le_rfl h2 hx h.true₁.2⟩

theorem weight_le (s : Span) (j : ℤ) : R.weight k (s.probe j).i (s.probe j).x₀ (s.probe j).x₁ (s.probe j).runs ≤ s.runs.length + R.wander k s := by
  have := (cutHigh_length s.s₀.2 (cutLow s.s₁.2 s.runs)).trans (cutLow_length s.s₁.2 s.runs)
  show (cutHigh s.s₀.2 (cutLow s.s₁.2 s.runs)).length + vary (R.turn k s.i) s.s₀.2 s.s₁.2 ≤ s.runs.length + vary (R.turn k s.i) s.s₀.2 s.s₁.2
  omega

/-! ### The turns -/

/-- What becomes of a task, if `b` says that it is finished. -/
def TurnOk (Q : Desk ν) (R : Row) (k : ℕ) (x : Span × Bool) (t : Turn Span (List Piece) Unit) : Prop :=
  (x.2 = true ∧ t = .done [(x.1.j₀, x.1.j₁, x.1.s₀.1 - (Q.before x.1.i x.1.j₀).val)]) ∨
    (x.2 = false ∧ ∃ v v' u u', Halves R k x.1 v v' u u' ∧ t = .split (x.1.left v u) (x.1.right v' u') ())

theorem turnsT_spec (hold : ∀ i j, (R.shape k).Feas i j → (Q.before i j).cost ≤ κ) : ∀ (C : List (Span × Bool)) (V V' U U' : List (Hit ν)), (∀ x ∈ C, TaskOk R k x.1) →
    List.Forall₂ (fun (x : Span × Bool) a => R.At k true x.1.i x.1.mid a.pair) (C.filter fun x => !x.2) V → List.Forall₂ (fun (x : Span × Bool) a => R.At k true x.1.i (x.1.mid + 1) a.pair) (C.filter fun x => !x.2) V' →
    List.Forall₂ (fun (x : Span × Bool) a => R.At k false x.1.i x.1.mid a.pair) (C.filter fun x => !x.2) U → List.Forall₂ (fun (x : Span × Bool) a => R.At k false x.1.i (x.1.mid + 1) a.pair) (C.filter fun x => !x.2) U' →
    List.Forall₂ (TurnOk Q R k) C (turnsT Q C V V' U U').val ∧ (turnsT Q C V V' U U').cost ≤ (C.map fun x => κ + 2 * x.1.runs.length + 3).sum + 1
  | [], V, V', U, U', _, _, _, _, _ => by simp [turnsT]
  | (s, true) :: C, V, V', U, U', hC, h1, h2, h3, h4 => by
    rw [List.filter_cons_of_neg (by simp)] at h1 h2 h3 h4
    obtain ⟨a, b⟩ := turnsT_spec hold C V V' U U' (fun x hx => hC x (List.mem_cons_of_mem _ hx)) h1 h2 h3 h4
    have hs := hC _ List.mem_cons_self
    have := hold _ _ (hs.feas le_rfl hs.exits.2.1)
    simp only [turnsT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.map_cons, List.sum_cons]
    exact ⟨.cons (Or.inl ⟨rfl, rfl⟩) a, by dsimp only at this; omega⟩
  | (s, false) :: C, V, V', U, U', hC, h1, h2, h3, h4 => by
    rw [List.filter_cons_of_pos (by simp)] at h1 h2 h3 h4
    obtain _ | ⟨v, h1⟩ := h1
    obtain _ | ⟨v', h2⟩ := h2
    obtain _ | ⟨u, h3⟩ := h3
    obtain _ | ⟨u', h4⟩ := h4
    obtain ⟨a, b⟩ := turnsT_spec hold C _ _ _ _ (fun x hx => hC x (List.mem_cons_of_mem _ hx)) h1 h2 h3 h4
    simp only [turnsT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.map_cons, List.sum_cons, (meetT_spec _ _ _).2]
    exact ⟨.cons (Or.inr ⟨rfl, _, _, _, _, ⟨v, v', u, u'⟩, rfl⟩) a, by omega⟩

theorem readyT_spec : ∀ (L : List Span) (T : List (Option ℤ)), L.length = T.length →
    (readyT L T).val = List.zipWith (fun s t => (s, s.ready t)) L T ∧ (readyT L T).cost = L.length + 1
  | [], [], _ => ⟨rfl, rfl⟩
  | s :: L, t :: T, h => by
    obtain ⟨h1, h2⟩ := readyT_spec L T (by simpa using h)
    simp only [readyT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.zipWith_cons_cons, List.length_cons]
    exact ⟨trivial, by omega⟩

/-! ### A finished task -/

/-- What the screen says about the box of a task. -/
def Told (R : Row) (k : ℕ) (s : Span) (t : Option ℤ) : Prop := ∀ v ∈ t, ∀ j, s.j₀ ≤ j → j ≤ s.j₁ → R.Ice k s.i j - R.F (k + 1) false s.i j = v

/-- **A finished task has one value**, by the four tests. -/
theorem TaskOk.finished (hR : R.Good D) (hk : k < R.g) {s : Span} (h : TaskOk R k s) {t : Option ℤ} (ht : Told R k s t) (hr : s.ready t = true) :
    ∀ j, s.j₀ ≤ j → j ≤ s.j₁ → R.turn (k + 1) s.i j = s.s₀.1 - R.F (k + 1) false s.i s.j₀ := by
  classical
  intro j h1 h2
  have e0 := hR.at_true hk (h.feas le_rfl h.exits.2.1) h.true₀
  unfold Span.ready at hr
  rw [Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with hr | hr
  · obtain rfl : j = s.j₀ := by omega
    unfold Row.turn; rw [e0]
  · split at hr
    case h_2 => simp at hr
    case h_1 p hp =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hside, heq⟩, hc⟩ := hr
      obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hc
      have o := hR.at_mono hk (h.feas le_rfl h.exits.2.1) (h.feas h.exits.2.1 le_rfl) le_rfl h.exits.2.1 h.true₀ h.true₁
      have hm := h.runs
      rw [hp] at hm
      obtain ⟨c1, c2⟩ := hm.one o
      have ex : ∀ b j, ∃ w, R.l s.i ≤ j → R.At k b s.i j w := fun b j => by
        by_cases q : R.l s.i ≤ j
        · obtain ⟨w, hw⟩ := at_exists k b q; exact ⟨w, fun _ => hw⟩
        · exact ⟨(0, 0), fun a => absurd a q⟩
      choose W hW using ex true
      choose H hH using ex false
      have l1 := h.exits.1
      have l2 := h.exits.2.1
      have w0 : W s.j₀ = s.s₀ := (hW _ l1).unique h.true₀
      have w1 : W s.j₁ = s.s₁ := (hW _ (l1.trans l2)).unique h.true₁
      have g0 : H s.j₀ = s.h₀ := (hH _ l1).unique h.ice₀
      have g1 : H s.j₁ = s.h₁ := (hH _ (l1.trans l2)).unique h.ice₁
      have key := hR.gap_const hk (p := p) (W := W) (H := H) h.name l1 h.exits.2.2 (fun j a _ => hW j (l1.trans a)) (fun j a _ => hH j (l1.trans a)) c2
        (by rw [w0]; omega) (by rw [w1]; omega) (by rw [g0, g1]; exact hside) (by rw [w0, w1, g0, g1]; exact heq) j h1 h2
      have t1 := ht v rfl j h1 h2
      have t2 := ht v rfl s.j₀ le_rfl l2
      have a1 := hR.at_true hk (h.feas h1 h2) (hW j (l1.trans h1))
      have a2 : (H j).1 = R.Ice k s.i j := (hH j (l1.trans h1)).1
      have a3 : s.h₀.1 = R.Ice k s.i s.j₀ := h.ice₀.1
      rw [w0, g0] at key
      unfold Row.turn
      omega

/-- **A task that is not finished has a reason**: more than one run, a border of a run between the frozen winners, a true change that is not constant, or a flag. -/
theorem TaskOk.reason (hR : R.Good D) (hk : k < R.g) {s : Span} (h : TaskOk R k s) {t : Option ℤ} (ht : Told R k s t) (hr : s.ready t = false) :
    s.j₀ < s.j₁ ∧ (1 ≤ s.more ∨ 1 ≤ s.cross ∨ ¬ Flat (R.turn (k + 1)) s.box ∨ t = none) := by
  unfold Span.ready at hr
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
  obtain ⟨h0, hr⟩ := hr
  refine ⟨lt_of_le_of_ne h.exits.2.1 h0, ?_⟩
  have o := hR.at_mono hk (h.feas le_rfl h.exits.2.1) (h.feas h.exits.2.1 le_rfl) le_rfl h.exits.2.1 h.true₀ h.true₁
  have o' := hR.at_mono hk (h.feas le_rfl h.exits.2.1) (h.feas h.exits.2.1 le_rfl) le_rfl h.exits.2.1 h.ice₀ h.ice₁
  have hm := h.runs
  split at hr
  case h_2 hn =>
    left
    have := hm.pos o
    unfold Span.more
    match hq : s.runs, hn with
    | [], _ => rw [hq] at this; simp at this
    | [p], hn => exact (hn p rfl).elim
    | _ :: _ :: _, _ => simp
  case h_1 p hp =>
    by_cases c1 : side p s.h₀.2 = side p s.h₁.2
    · by_cases c2 : s.s₀.1 - s.h₀.1 = s.s₁.1 - s.h₁.1
      · right; right; right
        simpa [c1, c2] using hr
      · cases t with
        | none => right; right; right; rfl
        | some v =>
          right; right; left
          rintro ⟨w, hw⟩
          have b1 := hw s.i s.j₀ ⟨⟨le_rfl, le_rfl⟩, le_rfl, h.exits.2.1⟩
          have b2 := hw s.i s.j₁ ⟨⟨le_rfl, le_rfl⟩, h.exits.2.1, le_rfl⟩
          have t1 := ht v rfl s.j₀ le_rfl h.exits.2.1
          have t2 := ht v rfl s.j₁ h.exits.2.1 le_rfl
          have a1 := hR.at_true hk (h.feas le_rfl h.exits.2.1) h.true₀
          have a2 := hR.at_true hk (h.feas h.exits.2.1 le_rfl) h.true₁
          have a3 : s.h₀.1 = R.Ice k s.i s.j₀ := h.ice₀.1
          have a4 : s.h₁.1 = R.Ice k s.i s.j₁ := h.ice₁.1
          unfold Row.turn at b1 b2
          omega
    · right; left
      unfold Span.cross
      rw [hp] at hm ⊢
      obtain ⟨c, -⟩ := hm.one o
      exact cross_pos (by omega) o' c1

end RangeLIS.Curve.Pass
