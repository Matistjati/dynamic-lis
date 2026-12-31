import RangeLIS.Curve.USLab

/-!
# Commands, dates and keys

**Paper:** `lem:joint`, `lem:layer-solvers`.

* `pre_event`, `pre_change`: the state before a command still has the date before it, or the same date.
* `upto_mid`: every date of the past has a state.
* `own_event`, `own_quiet`: the events of the group between two dates are those of the commands.
* `per_key`: the period at a key, from the last change of the family.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.PaperText.Below (Ev evsAt)
open RangeLIS.Curve.Ind

variable {A : Maker} {Z : Spec A} {W : Ind.Truth} {r : Script A} {S κ₀ k k' m D D' d : ℕ}

theorem own_len (I : Ind.Place) (v : ℕ) : (I.own W v (v + 1)).length ≤ 1 := by
  unfold Ind.Place.own
  refine (List.length_filter_le _ _).trans ?_
  unfold evsAt
  split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega

/-- The events of the commands are those of the file. -/
theorem event_file (hr : r.Right Z W S κ₀) {e : Ev} (hm : r.cs[m]? = some (d, .event e)) : ∃ v, d = v + 1 ∧ r.I.D₀ ≤ v ∧ v + 1 ≤ r.now ∧ r.I.own W v (v + 1) = [e] := by
  have me : (d, Cmd.event e) ∈ r.cs := List.mem_of_getElem? hm
  have dt : (d, e) ∈ r.I.dated W r.I.D₀ r.now := by rw [← hr.events]; exact List.mem_filterMap.2 ⟨_, me, rfl⟩
  unfold Ind.Place.dated at dt
  obtain ⟨D', d1, d2⟩ := List.mem_flatMap.1 dt
  obtain ⟨v', d3, d4⟩ := List.mem_map.1 d2
  obtain ⟨rfl, rfl⟩ : D' = d ∧ v' = e := by cases d4; exact ⟨rfl, rfl⟩
  rw [List.mem_range'_1] at d1
  obtain ⟨v, rfl⟩ : ∃ v, D' = v + 1 := ⟨D' - 1, by omega⟩
  rw [Nat.add_sub_cancel] at d3
  refine ⟨v, rfl, by omega, by omega, ?_⟩
  have := own_len (W := W) r.I v
  match h : r.I.own W v (v + 1), this with
  | [], _ => rw [h] at d3; exact absurd d3 List.not_mem_nil
  | [x], _ => rw [h] at d3; rw [List.mem_singleton.1 d3]

/-- An event of the file is a command. -/
theorem file_event (hr : r.Right Z W S κ₀) {v : ℕ} {e : Ev} (h1 : r.I.D₀ ≤ v) (h2 : v + 1 ≤ r.now) (he : e ∈ r.I.own W v (v + 1)) : ∃ i : ℕ, r.cs[i]? = some (v + 1, Cmd.event e) := by
  have dt : (v + 1, e) ∈ r.I.dated W r.I.D₀ r.now := by
    unfold Ind.Place.dated
    exact List.mem_flatMap.2 ⟨v + 1, List.mem_range'_1.2 (by omega), List.mem_map.2 ⟨e, by simpa using he, rfl⟩⟩
  rw [← hr.events] at dt
  obtain ⟨⟨a, c⟩, c1, c2⟩ := List.mem_filterMap.1 dt
  cases c with
  | event e' =>
    simp only [Cmd.event?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at c2
    obtain ⟨rfl, rfl⟩ := c2
    exact List.getElem?_of_mem c1
  | expose _ => simp [Cmd.event?] at c2
  | open_ _ _ => simp [Cmd.event?] at c2

theorem past_at (h : r.Upto k D) {i : ℕ} {c : ℕ × Cmd A.Cap} (hi : i < k) (hc : r.cs[i]? = some c) : c.1 ≤ D := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  exact h.past _ (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)

theorem future_at (h : r.Upto k D) {i : ℕ} {c : ℕ × Cmd A.Cap} (hi : k ≤ i) (hc : r.cs[i]? = some c) : D ≤ c.1 ∧ (c.2.change = false → D < c.1) := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  exact h.future _ (List.mem_drop_iff_getElem.2 ⟨i - k, by omega, by congr 1; omega⟩)

theorem order_at (hr : r.Right Z W S κ₀) {i j : ℕ} {c c' : ℕ × Cmd A.Cap} (h : i < j) (hc : r.cs[i]? = some c) (hc' : r.cs[j]? = some c') : c.1 ≤ c'.1 ∧ (c.2.change = true → c.1 < c'.1) := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hc'
  exact List.pairwise_iff_getElem.1 hr.order i j h1 h2 h

theorem mem_take {l : List (ℕ × Cmd A.Cap)} {c : ℕ × Cmd A.Cap} (h : c ∈ l.take k) : ∃ i < k, l[i]? = some c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 h; exact ⟨i, by omega, List.getElem?_eq_getElem _⟩

theorem mem_drop {l : List (ℕ × Cmd A.Cap)} {c : ℕ × Cmd A.Cap} (h : c ∈ l.drop k) : ∃ i ≥ k, l[i]? = some c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 h; exact ⟨k + i, by omega, List.getElem?_eq_getElem _⟩

/-- **Before an event.** -/
theorem pre_event (hr : r.Right Z W S κ₀) {v : ℕ} {e : Ev} (hm : r.cs[m]? = some (v + 1, .event e)) : r.Upto m v := by
  obtain ⟨v', e1, h1, h2, -⟩ := event_file hr hm
  obtain rfl : v' = v := by omega
  refine ⟨⟨(List.getElem?_eq_some_iff.1 hm).1.le, h1, by omega⟩, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨i, hi, hc⟩ := mem_take hc
    obtain ⟨o1, o2⟩ := order_at hr hi hc hm
    obtain ⟨a, c⟩ := c
    cases c with
    | event e' => have := event_dates hr hc hm hi; simp only at *; omega
    | expose _ => have := o2 rfl; simp only at *; omega
    | open_ _ _ => have := o2 rfl; simp only at *; omega
  · obtain ⟨i, hi, hc⟩ := mem_drop hc
    rcases hi.eq_or_lt with q | q
    · rw [← q, hm] at hc; obtain rfl := Option.some.inj hc; exact ⟨by simp, fun _ => by simp⟩
    · have := (order_at hr q hm hc).1; simp only at this; exact ⟨by omega, fun _ => by omega⟩

/-- **Before a change of the family.** -/
theorem pre_change (hr : r.Right Z W S κ₀) {c : Cmd A.Cap} (hc : c.change = true) (hm : r.cs[m]? = some (d, c)) : r.Upto m d := by
  have ins := hr.inside _ (List.mem_of_getElem? hm)
  refine ⟨⟨(List.getElem?_eq_some_iff.1 hm).1.le, ins⟩, fun c' hc' => ?_, fun c' hc' => ?_⟩
  · obtain ⟨i, hi, hc'⟩ := mem_take hc'; exact (order_at hr hi hc' hm).1
  · obtain ⟨i, hi, hc'⟩ := mem_drop hc'
    rcases hi.eq_or_lt with q | q
    · rw [← q, hm] at hc'; obtain rfl := Option.some.inj hc'; exact ⟨le_rfl, fun h => by rw [hc] at h; simp at h⟩
    · have := order_at hr q hm hc'; exact ⟨this.1, fun _ => this.2 hc⟩

/-- **Every date of the past has a state.** -/
theorem upto_mid (hr : r.Right Z W S κ₀) : ∀ {k D : ℕ}, r.Upto k D → ∀ {D' : ℕ}, r.I.D₀ ≤ D' → D' ≤ D → ∃ k' ≤ k, r.Upto k' D'
  | 0, D, h, D', h1, h2 => ⟨0, le_rfl, ⟨h.le.1, h1, h2.trans h.le.2.2⟩, fun c hc => by simp at hc, fun c hc => ⟨h2.trans (h.future c hc).1, fun k => h2.trans_lt ((h.future c hc).2 k)⟩⟩
  | k + 1, D, h, D', h1, h2 => by
    have hk : k < r.cs.length := h.le.1
    have hm : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem hk
    rcases hc : r.cs[k] with ⟨d, c⟩
    rw [hc] at hm
    rcases le_or_gt d D' with q | q
    · refine ⟨k + 1, le_rfl, ⟨h.le.1, h1, h2.trans h.le.2.2⟩, fun c' hc' => ?_, fun c' hc' => ⟨h2.trans (h.future c' hc').1, fun k => h2.trans_lt ((h.future c' hc').2 k)⟩⟩
      obtain ⟨i, hi, hc'⟩ := mem_take hc'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with p | rfl
      · exact (order_at hr p hc' hm).1.trans q
      · rename_i hx; rw [hm] at hx; obtain rfl := Option.some.inj hx; exact q
    · have : ∃ E ≥ D', r.Upto k E := by
        cases hch : c.change with
        | true => exact ⟨d, q.le, pre_change hr hch hm⟩
        | false =>
          cases c with
          | event e =>
            obtain ⟨v, rfl, -⟩ := event_file hr hm
            exact ⟨v, by omega, pre_event hr hm⟩
          | expose _ => simp [Cmd.change] at hch
          | open_ _ _ => simp [Cmd.change] at hch
      obtain ⟨E, e1, e2⟩ := this
      obtain ⟨k', a, b⟩ := upto_mid hr e2 h1 e1
      exact ⟨k', by omega, b⟩

/-- **No command, no event.** -/
theorem own_quiet (hr : r.Right Z W S κ₀) (h : r.Upto k D) (h' : r.Upto k D') {v : ℕ} (h1 : D ≤ v) (h2 : v < D') : r.I.own W v (v + 1) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
  obtain ⟨i, hi⟩ := file_event hr (h.le.2.1.trans h1) (by have := h'.le.2.2; omega) he
  rcases lt_or_ge i k with q | q
  · have := past_at h q hi; simp only at this; omega
  · have := (future_at h' q hi).2 rfl; simp only at this; omega

theorem seen_quiet {I : Ind.Place} {v : ℕ} (h : I.own W v (v + 1) = []) (b : Box) : I.seen W b v = 0 := by unfold Ind.Place.seen; rw [h]; rfl

theorem seen_event {I : Ind.Place} {v : ℕ} {e : Ev} (h : I.own W v (v + 1) = [e]) (b : Box) : I.seen W b v = if b.Sees e.c.2 then 1 else 0 := by
  unfold Ind.Place.seen; rw [h]; by_cases c : b.Sees e.c.2 <;> simp [c]

theorem loc_quiet (hr : r.Right Z W S κ₀) (h : r.Upto k D) (h' : r.Upto k D') (hD : D ≤ D') : r.I.loc W D' = r.I.loc W D := by
  have aux : ∀ E, D ≤ E → E ≤ D' → r.I.own W D E = [] := fun E h1 => by
    induction E, h1 using Nat.le_induction with
    | base => intro _; exact List.length_eq_zero_iff.1 (by have := Ind.Place.loc_add (W := W) (I := r.I) h.le.2.1 (le_refl D); omega)
    | succ E h1 ih => intro h2; rw [Ind.Place.own_split h1 (Nat.le_succ E), ih (by omega), own_quiet hr h h' h1 (by omega)]; rfl
  rw [Ind.Place.loc_add h.le.2.1 hD, aux D' hD le_rfl, List.length_nil, Nat.add_zero]

/-! ### Periods -/

theorem mem_starts {π : ℕ} : π ∈ r.starts k ↔ ∃ i < k, ∃ c, r.cs[i]? = some (π, c) ∧ c.change = true := by
  unfold Script.starts
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, c⟩, h1, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h1
    obtain ⟨i, hi, e⟩ := mem_take h1
    exact ⟨i, hi, c, e, h2⟩
  · rintro ⟨i, hi, c, e, h2⟩
    obtain ⟨h1, e⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨(π, c), List.mem_filter.2 ⟨List.mem_take_iff_getElem.2 ⟨i, by omega, e⟩, h2⟩, rfl⟩

theorem starts_split (h : k ≤ k') : r.starts k' = r.starts k ++ (((r.cs.take k').drop k).filter fun c => c.2.change).map Prod.fst := by
  unfold Script.starts
  rw [← List.map_append, ← List.filter_append]
  congr 2
  conv_lhs => rw [← List.take_append_drop k (r.cs.take k'), List.take_take, min_eq_left h]

/-- The last period begins before the present key. -/
theorem last_key (h : r.Upto k D) {π : ℕ} (hπ : (r.starts k).getLast? = some π) : 2 * π + 1 ≤ keyAt r k D := by
  obtain ⟨i, hi, c, e, -⟩ := mem_starts.1 (List.mem_of_getLast? hπ)
  have := past_at h hi e
  unfold keyAt
  rw [hπ]
  split_ifs with q
  · have := Option.some.inj q; omega
  · have : π ≠ D := fun e => q (by rw [e])
    simp only at *; omega

/-- **The period at a key**: from the last change until the present key it is the last one, in all later states too. -/
theorem per_key (hr : r.Right Z W S κ₀) (hk : k ≤ k') (h : r.Upto k D) {π κ : ℕ} (hπ : (r.starts k).getLast? = some π) (h1 : 2 * π + 1 ≤ κ) (h2 : κ ≤ keyAt r k D) : perOf (r.starts k') κ = π := by
  unfold perOf
  rw [starts_split hk, List.filter_append]
  have e : ((((r.cs.take k').drop k).filter fun c => c.2.change).map Prod.fst).filter (fun π => decide (2 * π + 1 ≤ κ)) = [] := by
    refine List.filter_eq_nil_iff.2 fun π' hπ' q => ?_
    have q := of_decide_eq_true q
    obtain ⟨⟨a, c⟩, c1, rfl⟩ := List.mem_map.1 hπ'
    obtain ⟨c1, c2⟩ := List.mem_filter.1 c1
    obtain ⟨i, hi, e⟩ := mem_drop c1
    have e : r.cs[i]? = some (a, c) := by
      rw [List.getElem?_take] at e; split_ifs at e; exact e
    have f := (future_at h hi e).1
    unfold keyAt at h2
    split_ifs at h2 with p
    · obtain ⟨i', hi', c', e', ch⟩ := mem_starts.1 (List.mem_of_getLast? p)
      have := (order_at hr (hi'.trans_le hi) e' e).2 ch
      simp only at *; omega
    · simp only at *; omega
  rw [e, List.append_nil]
  obtain ⟨L, hL⟩ : ∃ L, r.starts k = L ++ [π] := by
    have ne : r.starts k ≠ [] := fun h => by rw [h] at hπ; simp at hπ
    refine ⟨(r.starts k).dropLast, ?_⟩
    rw [List.getLast?_eq_getLast_of_ne_nil ne] at hπ
    rw [← Option.some.inj hπ]; exact (List.dropLast_append_getLast ne).symm
  have e1 : [π].filter (fun π => decide (2 * π + 1 ≤ κ)) = [π] := by simp only [List.filter_cons, List.filter_nil, decide_eq_true h1, if_true]
  rw [hL, List.filter_append, e1, List.getLast?_append]
  rfl

end RangeLIS.Curve.Quest
