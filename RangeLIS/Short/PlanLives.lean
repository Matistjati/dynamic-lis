import RangeLIS.Short.ClaimsLives
import RangeLIS.Curve.CInvE

/-!
# Short proof, composition 9: the life of a part is right

**Paper:** `sec:periods`.  **`child_right`**: if the parent is used rightly (`Life.Right`), then each part that gets its commands by `thin` is used rightly.  So the claims of the parts can be used in the proof of the claim of the whole, at every level.

`Alt`: the form of a list of commands: events, and `finish` followed by `renew` at the same date; at the end `finish` alone.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev evsAt)
open RangeLIS.Curve.Ind (Truth Place)

/-- Events, and saves. -/
inductive Alt : List (ℕ × Cmd) → Prop
  | nil : Alt []
  | event (D : ℕ) (v : Ev) {l : List (ℕ × Cmd)} : Alt l → Alt ((D, .event v) :: l)
  | last (D : ℕ) : Alt [(D, .finish)]
  | save (D : ℕ) {l : List (ℕ × Cmd)} : Alt l → Alt ((D, .finish) :: (D, .renew) :: l)

/-- The form in `Life.Right`. -/
def Form (l : List (ℕ × Cmd)) : Prop := (∀ k D, l[k]? = some (D, .finish) → k + 1 < l.length → l[k + 1]? = some (D, .renew)) ∧ ∀ k D, l[k]? = some (D, .renew) → 1 ≤ k ∧ l[k - 1]? = some (D, .finish)

theorem Alt.form {l : List (ℕ × Cmd)} (h : Alt l) : Form l := by
  induction h with
  | nil => exact ⟨fun k D h => by simp at h, fun k D h => by simp at h⟩
  | event D v _ ih =>
    refine ⟨fun k D' h h' => ?_, fun k D' h => ?_⟩
    · cases k with
      | zero => simp at h
      | succ k => exact ih.1 k D' h (by simpa using h')
    · cases k with
      | zero => simp at h
      | succ k =>
        obtain ⟨a, b⟩ := ih.2 k D' h
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' a
        exact ⟨by omega, b⟩
  | last D =>
    refine ⟨fun k D' h h' => ?_, fun k D' h => ?_⟩
    · simp at h'
    · cases k <;> simp at h
  | @save D l _ ih =>
    refine ⟨fun k D' h h' => ?_, fun k D' h => ?_⟩
    · match k, h, h' with
      | 0, h, _ => simp at h; subst h; rfl
      | 1, h, _ => simp at h
      | k + 2, h, h' => exact ih.1 k D' h (by simp only [List.length_cons] at h'; omega)
    · match k, h with
      | 0, h => simp at h
      | 1, h => simp at h; subst h; exact ⟨le_rfl, rfl⟩
      | k + 2, h =>
        obtain ⟨a, b⟩ := ih.2 k D' h
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' a
        exact ⟨by omega, b⟩

theorem Form.alt : ∀ {l : List (ℕ × Cmd)}, Form l → Alt l
  | [], _ => .nil
  | (D, .event v) :: l, h => .event D v (Form.alt ⟨fun k D' a b => h.1 (k + 1) D' a (by simpa using b), fun k D' a => by
      obtain ⟨-, b⟩ := h.2 (k + 1) D' a
      cases k with
      | zero => simp at b
      | succ k => exact ⟨by omega, b⟩⟩)
  | [(D, .finish)], _ => .last D
  | (D, .finish) :: c :: l, h => by
    have e := h.1 0 D rfl (by simp)
    simp at e; subst e
    exact .save D (Form.alt ⟨fun k D' a b => h.1 (k + 2) D' a (by simp only [List.length_cons]; omega), fun k D' a => by
      obtain ⟨-, b⟩ := h.2 (k + 2) D' a
      cases k with
      | zero => simp at b
      | succ k => exact ⟨by omega, b⟩⟩)
  | (D, .renew) :: l, h => by have := (h.2 0 D rfl).1; omega

/-- A segment that begins after a `renew`, or at the beginning, has the form. -/
theorem Form.segment {l : List (ℕ × Cmd)} (h : Form l) {k₀ k₁ : ℕ} (h0 : ∀ D, l[k₀]? ≠ some (D, .renew)) : Form ((l.take k₁).drop k₀) := by
  have at_ : ∀ k, ((l.take k₁).drop k₀)[k]? = if k₀ + k < k₁ then l[k₀ + k]? else none := fun k => by
    rw [List.getElem?_drop, List.getElem?_take]
  refine ⟨fun k D a b => ?_, fun k D a => ?_⟩
  · rw [List.length_drop, List.length_take] at b
    rw [at_] at a ⊢
    rw [ite_eq_left (by omega)] at a ⊢
    exact h.1 (k₀ + k) D a (by omega)
  · rw [at_] at a
    split_ifs at a with c
    obtain ⟨-, b⟩ := h.2 _ D a
    have k1 : 1 ≤ k := by
      by_contra n
      obtain rfl : k = 0 := by omega
      exact h0 D a
    refine ⟨k1, ?_⟩
    rw [at_, ite_eq_left (by omega), show k₀ + (k - 1) = k₀ + k - 1 by omega]
    exact b

variable {F : Ev → Option Ev}

theorem thin_alt {l : List (ℕ × Cmd)} (h : Alt l) : ∀ b, Alt (thin F b l) := by
  induction h with
  | nil => exact fun b => .nil
  | event D v _ ih =>
    intro b
    unfold thin
    cases F v with
    | none => exact ih b
    | some v' => exact .event D v' (ih true)
  | last D => intro b; cases b <;> simp only [thin]; exacts [.nil, .last D]
  | save D _ ih => intro b; cases b <;> simp only [thin]; exacts [ih false, .save D (ih false)]

/-- Each `finish` for a part comes after an event since its last save. -/
theorem thin_paid : ∀ (l : List (ℕ × Cmd)) (b : Bool) (pre : List (ℕ × Cmd)) (D : ℕ) (post : List (ℕ × Cmd)), thin F b l = pre ++ (D, .finish) :: post →
    (b = true ∧ ∀ c ∈ pre, c.2.isRenew = false) ∨ ∃ p₁ x p₂, pre = p₁ ++ x :: p₂ ∧ x.2.event?.isSome ∧ ∀ c ∈ p₂, c.2.isRenew = false
  | [], _, pre, _, _, h => by simp [thin] at h
  | (D', .event v) :: l, b, pre, D, post, h => by
    unfold thin at h
    cases e : F v with
    | none => rw [e] at h; exact thin_paid l b pre D post h
    | some v' =>
      rw [e] at h
      cases pre with
      | nil => simp at h
      | cons c pre =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rcases thin_paid l true pre D post h with ⟨-, a⟩ | ⟨p₁, x, p₂, a, a', a''⟩
        · exact .inr ⟨[], _, pre, rfl, rfl, a⟩
        · exact .inr ⟨_ :: p₁, x, p₂, by rw [a]; rfl, a', a''⟩
  | (D', .finish) :: l, b, pre, D, post, h => by
    cases b with
    | false => exact thin_paid l false pre D post (by simpa [thin] using h)
    | true =>
      simp only [thin, ite_true] at h
      cases pre with
      | nil => exact .inl ⟨rfl, fun c hc => by cases hc⟩
      | cons c pre =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rcases thin_paid l true pre D post h with ⟨-, a⟩ | ⟨p₁, x, p₂, a, a', a''⟩
        · exact .inl ⟨rfl, fun c hc => by rcases List.mem_cons.1 hc with rfl | hc; exacts [rfl, a c hc]⟩
        · exact .inr ⟨_ :: p₁, x, p₂, by rw [a]; rfl, a', a''⟩
  | (D', .renew) :: l, b, pre, D, post, h => by
    cases b with
    | false => exact thin_paid l false pre D post (by simpa [thin] using h)
    | true =>
      simp only [thin, ite_true] at h
      cases pre with
      | nil => simp at h
      | cons c pre =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rcases thin_paid l false pre D post h with ⟨a, -⟩ | ⟨p₁, x, p₂, a, a', a''⟩
        · cases a
        · exact .inr ⟨_ :: p₁, x, p₂, by rw [a]; rfl, a', a''⟩

/-- The date of a command, and whether it is an event. -/
def mark (c : ℕ × Cmd) : ℕ × Bool := (c.1, c.2.event?.isSome)

theorem thin_marks : ∀ (l : List (ℕ × Cmd)) (b : Bool), ((thin F b l).map mark).Sublist (l.map mark)
  | [], _ => List.Sublist.refl _
  | (D', .event v) :: l, b => by
    unfold thin
    cases F v with
    | none => exact (thin_marks l b).trans (List.sublist_cons_self _ _)
    | some v' => exact (thin_marks l true).cons_cons _
  | (D', .finish) :: l, b => by
    cases b <;> simp only [thin]
    · exact (thin_marks l false).trans (List.sublist_cons_self _ _)
    · exact (thin_marks l true).cons_cons _
  | (D', .renew) :: l, b => by
    cases b <;> simp only [thin]
    · exact (thin_marks l false).trans (List.sublist_cons_self _ _)
    · exact (thin_marks l false).cons_cons _

/-- The events of a list with their dates. -/
def evs (l : List (ℕ × Cmd)) : List (ℕ × Ev) := l.filterMap fun c => c.2.event?.map fun v => (c.1, v)

theorem thin_evs : ∀ (l : List (ℕ × Cmd)) (b : Bool), evs (thin F b l) = (evs l).filterMap fun x => (F x.2).map fun v => (x.1, v)
  | [], _ => rfl
  | (D', .event v) :: l, b => by
    have e0 : evs ((D', .event v) :: l) = (D', v) :: evs l := rfl
    rw [e0]
    unfold thin
    cases e : F v with
    | none => rw [List.filterMap_cons, e]; exact thin_evs l b
    | some v' =>
      rw [List.filterMap_cons, e]
      show (D', v') :: evs (thin F true l) = (D', v') :: _
      rw [thin_evs l true]
  | (D', .finish) :: l, b => by cases b <;> exact thin_evs l _
  | (D', .renew) :: l, b => by cases b <;> exact thin_evs l false

/-! ### The events of a part -/

variable {W : Truth} {b : ℕ} {I J : Place}

theorem own_toward (sub : ∀ v : Ev, (toward W.X W.n I.g J v).isSome → v.InBox I.a I.b I.d I.e) (u t : ℕ) : J.own W u t = (I.own W u t).filterMap (toward W.X W.n I.g J) := by
  have key : ∀ l : List Ev, (l.map fun v => if J.g = I.g then v else v.turn W.X W.n).filter (fun v => decide (v.InBox J.a J.b J.d J.e)) = (l.filter fun v => decide (v.InBox I.a I.b I.d I.e)).filterMap (toward W.X W.n I.g J) := fun l => by
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons, ih]
      by_cases h : (if J.g = I.g then v else v.turn W.X W.n).InBox J.a J.b J.d J.e
      · have e : toward W.X W.n I.g J v = some (if J.g = I.g then v else v.turn W.X W.n) := by unfold toward; exact ite_eq_left h
        have hv := sub v (by rw [e]; rfl)
        rw [ite_eq_left (decide_eq_true h), ite_eq_left (decide_eq_true hv), List.filterMap_cons, e]
      · have e : toward W.X W.n I.g J v = none := by unfold toward; exact ite_eq_right h
        rw [ite_eq_right (by rw [decide_eq_true_eq]; exact h)]
        split_ifs
        · rw [List.filterMap_cons, e]
        · rfl
  unfold Place.own
  rw [← key]
  congr 1
  unfold evsAt
  have tt : ∀ l : List Ev, (l.map (Ev.turn W.X W.n)).map (Ev.turn W.X W.n) = l := fun l => by
    rw [List.map_map]
    refine (List.map_congr_left fun v _ => ?_).trans (List.map_id l)
    show (⟨PaperText.Below.turnPt W.X W.n (PaperText.Below.turnPt W.X W.n v.c), v.ins⟩ : Ev) = v
    rw [PaperText.Below.turnPt_turnPt]
  cases hJ : J.g <;> cases hI : I.g <;> simp [tt, -List.map_map]

theorem dated_toward (sub : ∀ v : Ev, (toward W.X W.n I.g J v).isSome → v.InBox I.a I.b I.d I.e) (u t : ℕ) :
    J.dated W u t = (I.dated W u t).filterMap fun x => (toward W.X W.n I.g J x.2).map fun v => (x.1, v) := by
  unfold Place.dated
  rw [List.filterMap_flatMap]
  refine List.flatMap_congr fun D _ => ?_
  rw [own_toward sub, List.map_filterMap, List.filterMap_map]
  rfl

theorem dated_dates {u t : ℕ} (h : u ≤ t) : ∀ x ∈ I.dated W u t, u < x.1 ∧ x.1 ≤ t := fun x hx => by
  obtain ⟨D, hD, h2⟩ := List.mem_flatMap.1 hx
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 h2
  have := List.mem_range'_1.1 hD
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

end RangeLIS.Short
