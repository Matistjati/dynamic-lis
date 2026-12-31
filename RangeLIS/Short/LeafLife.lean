import RangeLIS.Short.ClockPoints
import RangeLIS.Short.PlanChild
import RangeLIS.Curve.BWorld

/-!
# Units without calculations, part 1: one command of a right life

**Paper (short proof):** `sec:periods`, `lem:prices`.

* `pts_list`: the points of a place are the list `listOf` of the small triangles.
* `Life.date_succ`, `Life.saved_succ`: the dates after one command more.
* **`Life.Right.event_step`**: an event is the only one of the place since the date before; **`Life.Right.calm_step`**: at `finish` and `renew` nothing has happened.
* `pend`: the events that no `finish` has paid for; **`paid`**: if an event costs `≤ C` and a `finish` `≤ C` for each event since the last save, then all commands cost `≤ 2 C` for each event.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Little (listOf actOn mem_listOf listOf_sorted dated_succ dated_self)

variable {W : Truth} {b : ℕ} {r : Life} {k D : ℕ} {v : Ev} {I : Place}

theorem pts_list (hW : W.Ok b) (I : Place) (D : ℕ) : ptsOf W I D = listOf W I D := by
  refine Clock.rise_eq (Clock.pts_rise hW) (listOf_sorted hW I D) fun c => ?_
  rw [Clock.mem_pts, mem_listOf]
  unfold Place.pop
  rw [Finset.mem_filter]

/-! ### Dates -/

theorem take_one {α : Type} {l : List α} {c : α} (h : l[k]? = some c) : l.take (k + 1) = l.take k ++ [c] := by rw [List.take_add_one, h]; rfl

theorem Life.date_zero : r.date 0 = r.G.I.D₀ := by simp [Life.date]
theorem Life.saved_zero : r.saved 0 = r.G.I.D₀ := by simp [Life.saved]
theorem Life.fin_zero : ¬ r.fin 0 := fun ⟨_, h⟩ => by simp at h

theorem Life.date_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.date (k + 1) = c.1 := by simp [Life.date, take_one h]

theorem Life.saved_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.saved (k + 1) = if c.2.isRenew then c.1 else r.saved k := by
  unfold Life.saved
  rw [take_one h, List.filter_append]
  by_cases e : c.2.isRenew <;> simp [e]

theorem Life.fin_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.fin (k + 1) ↔ c.2 = .finish := by
  unfold Life.fin
  rw [take_one h, List.getLast?_append]
  constructor
  · rintro ⟨D, e⟩
    simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at e
    rw [e]
  · intro e
    exact ⟨c.1, by simp [← e]⟩

theorem Life.events_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.events (k + 1) = r.events k + if c.2.event?.isSome then 1 else 0 := by
  unfold Life.events
  rw [take_one h, List.countP_append, List.countP_singleton]

/-- The last save is not after the present date. -/
theorem Life.Right.saved_le (h : r.Right W) : ∀ k, r.G.I.D₀ ≤ r.saved k ∧ r.saved k ≤ r.date k
  | 0 => by rw [Life.date_zero, Life.saved_zero]; exact ⟨le_rfl, le_rfl⟩
  | k + 1 => by
    obtain ⟨a, b⟩ := Life.Right.saved_le h k
    cases e : r.cs[k]? with
    | none =>
      have l := List.getElem?_eq_none_iff.1 e
      have t : r.cs.take (k + 1) = r.cs.take k := by rw [List.take_of_length_le l, List.take_of_length_le (by omega)]
      unfold Life.saved Life.date at *
      rw [t]; exact ⟨a, b⟩
    | some c =>
      have m := (h.between (Nat.le_succ k)).1
      rw [Life.date_succ e] at m ⊢
      rw [Life.saved_succ e]
      split_ifs
      · exact ⟨a.trans (b.trans m), le_rfl⟩
      · exact ⟨a, b.trans m⟩

/-! ### The commands -/

theorem Life.Right.told (h : r.Right W) {c : ℕ × Cmd} (e : r.cs[k]? = some c) : evs [c] = r.G.I.dated W (r.date k) c.1 := by
  have m := (h.between (Nat.le_succ k)).2.1
  rw [Life.date_succ e, take_one e, List.drop_append_of_le_length, List.drop_eq_nil_of_le, List.nil_append] at m
  · exact m
  · rw [List.length_take]; omega
  · have := (List.getElem?_eq_some_iff.1 e).1
    rw [List.length_take]; omega

theorem own_nil_iff {u t : ℕ} (h : u ≤ t) : I.dated W u t = [] ↔ I.own W u t = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, Curve.Ind.Comp.dated_length h]

theorem Life.Right.le_succ (h : r.Right W) {c : ℕ × Cmd} (e : r.cs[k]? = some c) : r.date k ≤ c.1 := by
  have := (h.between (Nat.le_succ k)).1; rwa [Life.date_succ e] at this

/-- **At `finish` and `renew` nothing has happened.** -/
theorem Life.Right.calm_step (h : r.Right W) {c : ℕ × Cmd} (e : r.cs[k]? = some c) (hc : c.2.event? = none) : r.G.I.own W (r.date k) c.1 = [] := by
  rw [← own_nil_iff (h.le_succ e), ← h.told e]
  simp [evs, hc]

/-- **An event is the only one** of the place since the last command, and it comes at its date. -/
theorem Life.Right.event_step (h : r.Right W) (e : r.cs[k]? = some (D, .event v)) : ∃ t, D = t + 1 ∧ r.date k ≤ t ∧ r.G.I.own W (r.date k) t = [] ∧ r.G.I.own W t D = [v] := by
  have m := h.told e
  have lt : r.date k < D := by
    have : (D, v) ∈ r.G.I.dated W (r.date k) D := by rw [← m]; simp [evs, Cmd.event?]
    exact (dated_dates (h.le_succ e) _ this).1
  obtain ⟨t, rfl⟩ : ∃ t, D = t + 1 := ⟨D - 1, by omega⟩
  have ht : r.date k ≤ t := by omega
  change [(t + 1, v)] = r.G.I.dated W (r.date k) (t + 1) at m
  rw [dated_succ ht] at m
  have n : r.G.I.dated W (r.date k) t = [] := by
    cases q : r.G.I.dated W (r.date k) t with
    | nil => rfl
    | cons x l =>
      rw [q, List.cons_append] at m
      have e1 := (List.cons.inj m).1
      have := (dated_dates ht x (by rw [q]; exact List.mem_cons_self)).2
      rw [← e1] at this
      exact absurd this (Nat.not_succ_le_self t)
  rw [n, List.nil_append] at m
  refine ⟨t, rfl, ht, (own_nil_iff ht).1 n, ?_⟩
  have := congrArg (List.map Prod.snd) m
  simpa [Function.comp_def] using this.symm

/-- The number of events is that of the commands. -/
theorem Life.Right.count (h : r.Right W) : ∀ k, r.events k = (r.G.I.own W r.G.I.D₀ (r.date k)).length
  | 0 => by
    rw [Life.date_zero, (own_nil_iff le_rfl).1 (dated_self _)]; simp [Life.events]
  | k + 1 => by
    have ih := Life.Right.count h k
    cases e : r.cs[k]? with
    | none =>
      have l := List.getElem?_eq_none_iff.1 e
      have t : r.cs.take (k + 1) = r.cs.take k := by rw [List.take_of_length_le l, List.take_of_length_le (by omega)]
      unfold Life.events Life.date at *
      rw [t]; exact ih
    | some c =>
      have q := congrArg List.length (h.told e)
      rw [Curve.Ind.Comp.dated_length (h.le_succ e)] at q
      rw [Life.events_succ e, Life.date_succ e, ih, Place.own_split (h.dates k).1.1 (h.le_succ e), List.length_append, ← q]
      congr 1
      cases hc : c.2.event? <;> simp [evs, hc]

/-! ### Who pays -/

open Classical in
/-- The events that no `finish` has paid for. -/
noncomputable def pend (W : Truth) (r : Life) (k : ℕ) : ℕ := if r.fin k then 0 else (r.G.I.own W (r.saved k) (r.date k)).length

/-- **The commands of a life are paid by its events.** -/
theorem paid (h : r.Right W) {f : ℕ → ℕ} {C : ℕ} (hE : ∀ k D v, r.cs[k]? = some (D, .event v) → f k ≤ C) (hR : ∀ k D, r.cs[k]? = some (D, .renew) → f k = 0)
    (hF : ∀ k D, r.cs[k]? = some (D, .finish) → f k ≤ C * (r.G.I.own W (r.saved k) D).length) : ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, f i + C * pend W r k ≤ 2 * C * r.events k
  | 0, _ => by
    have : pend W r 0 = 0 := by
      unfold pend; rw [Life.saved_zero, Life.date_zero, (own_nil_iff le_rfl).1 (dated_self _)]; simp
    simp [this]
  | k + 1, hk => by
    have ih := paid h hE hR hF k (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    generalize r.cs[k] = c at e
    obtain ⟨D, c⟩ := c
    rw [Finset.sum_range_succ, Life.events_succ e]
    have sl := h.saved_le k
    cases c with
    | event v =>
      obtain ⟨t, rfl, h1, h2, h3⟩ := h.event_step e
      have p : pend W r (k + 1) ≤ pend W r k + 1 := by
        unfold pend
        have nf : ¬ r.fin k := fun ⟨D', hD⟩ => by
          rw [List.getLast?_take] at hD
          split_ifs at hD with h0
          · have g : r.cs[k - 1]? = some (D', .finish) := by
              rw [List.getElem?_eq_getElem (by omega)] at hD ⊢; simpa using hD
            have := (h.finish _ _ g).2 (by omega)
            rw [show k - 1 + 1 = k by omega, e] at this; cases this
        rw [if_neg nf, if_neg (fun q => by cases (Life.fin_succ e).1 q), Life.saved_succ e, Life.date_succ e]
        change (r.G.I.own W (r.saved k) (t + 1)).length ≤ _
        rw [Place.own_split sl.2 (h1.trans (Nat.le_succ t)), Place.own_split h1 (Nat.le_succ t), h2, h3, List.nil_append, List.length_append]; rfl
      have := hE k _ _ e
      have m := Nat.mul_le_mul_left C p
      simp only [Cmd.event?, Option.isSome_some, if_true]
      rw [Nat.mul_add] at m ⊢
      omega
    | finish =>
      have p : pend W r (k + 1) = 0 := by unfold pend; rw [if_pos ((Life.fin_succ e).2 rfl)]
      have q : pend W r k = (r.G.I.own W (r.saved k) D).length := by
        unfold pend
        have nf : ¬ r.fin k := fun ⟨D', hD⟩ => by
          rw [List.getLast?_take] at hD
          split_ifs at hD with h0
          · have g : r.cs[k - 1]? = some (D', .finish) := by
              rw [List.getElem?_eq_getElem (by omega)] at hD ⊢; simpa using hD
            have := (h.finish _ _ g).2 (by omega)
            rw [show k - 1 + 1 = k by omega, e] at this; cases this
        rw [if_neg nf, Place.own_split sl.2 (h.le_succ e), h.calm_step e rfl, List.append_nil]
      have := hF k _ e
      rw [q] at ih
      simp only [p, Cmd.event?, Option.isSome_none, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero]
      omega
    | renew =>
      have p : pend W r (k + 1) = 0 := by
        unfold pend
        rw [Life.saved_succ e, Life.date_succ e]
        simp only [Cmd.isRenew, if_true]
        rw [(own_nil_iff le_rfl).1 (dated_self _)]; simp
      have := hR k _ e
      simp only [p, this, Cmd.event?, Option.isSome_none, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero]
      omega

end RangeLIS.Short
