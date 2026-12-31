import RangeLIS.Curve.IStep
import RangeLIS.Curve.OScript

/-!
# D6: commands and dates

**Paper:** `lem:setup`.

`dateOf r k` is the date after `k` commands.  Between it and the next command there is no event of the group: `event_step`, `change_step`, `rest_step`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (Ev evsAt)

variable {A : Maker} {Z : Spec A} {W : Truth} {r : Script A} {S κ₀ k D : ℕ} {I : Place}

namespace Place

theorem dated_in {u t : ℕ} {x : ℕ × Ev} (h : x ∈ I.dated W u t) : u < x.1 ∧ x.1 ≤ t := by
  unfold dated at h
  obtain ⟨D, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 h2
  rw [List.mem_range'_1] at h1
  exact ⟨by show u < D; omega, by show D ≤ t; omega⟩

theorem dated_cut {u v : ℕ} (h : u ≤ v) : ∀ {t : ℕ}, v ≤ t → I.dated W u t = I.dated W u v ++ I.dated W v t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rw [dated_birth, List.append_nil]
  | succ t ht ih => rw [dated_succ I (h.trans ht), ih, dated_succ I ht, List.append_assoc]

theorem dated_len {u t : ℕ} (h : u ≤ t) : (I.dated W u t).length = (I.own W u t).length := by
  induction t, h using Nat.le_induction with
  | base =>
    rw [dated_birth]
    have : (W.es.take u).drop u = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    unfold own evsAt; split_ifs <;> simp [this]
  | succ t ht ih => rw [dated_succ I ht, List.length_append, ih, own_split ht (Nat.le_succ t), List.length_append, List.length_map]

/-- The dates of the events rise. -/
theorem dated_rise (u t : ℕ) : (I.dated W u t).Pairwise fun x y => x.1 < y.1 := by
  unfold dated
  rw [List.pairwise_flatMap]
  constructor
  · intro D _
    have len : (I.own W (D - 1) D).length ≤ 1 := by
      unfold own
      refine (List.length_filter_le _ _).trans ?_
      unfold evsAt
      split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
    match I.own W (D - 1) D, len with
    | [], _ => simp
    | [_], _ => simp
  · refine (List.pairwise_lt_range' (s := u + 1) (n := t - u)).imp fun {a b} hab x hx y hy => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact hab

/-- A box inside hears those events that it sees. -/
theorem dated_sub {b : Box} (h : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) (u₀ u t : ℕ) : (Place.mk I.g I.a I.b b.r₁ b.c₂ u₀).dated W u t = (I.dated W u t).filter fun v => decide (b.Sees v.2.c.2) := by
  unfold dated
  rw [List.filter_flatMap]
  congr 1
  funext D
  rw [List.filter_map]
  congr 1
  unfold own
  rw [List.filter_filter]
  refine List.filter_congr fun v _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq]
  unfold Box.Sees PaperText.Below.Ev.InBox
  omega

end Place

namespace Script

/-- The date after `k` commands. -/
def dateAt (r : Script A) (k : ℕ) : ℕ := (((r.cs.take k).getLast?).map Prod.fst).getD r.I.D₀

theorem dateAt_zero : r.dateAt 0 = r.I.D₀ := rfl

theorem dateAt_succ {m : ℕ} {c : ℕ × Cmd A.Cap} (h : r.cs[m]? = some c) : r.dateAt (m + 1) = c.1 := by
  unfold dateAt; rw [List.take_add_one, h]; simp

theorem dateAt_ge (hr : r.Right Z W S κ₀) {m : ℕ} (hm : m ≤ r.cs.length) : r.I.D₀ ≤ r.dateAt m ∧ r.dateAt m ≤ r.now := by
  cases m with
  | zero => exact ⟨le_rfl, hr.span.1⟩
  | succ m =>
    have h := List.getElem?_eq_getElem (show m < r.cs.length by omega)
    rw [dateAt_succ h]; exact hr.inside _ (List.getElem_mem _)

/-- Earlier commands have dates until `dateAt k`. -/
theorem dateAt_past (hr : r.Right Z W S κ₀) {j m : ℕ} {c : ℕ × Cmd A.Cap} (hj : r.cs[j]? = some c) (h : j < m) (hm : m ≤ r.cs.length) : c.1 ≤ r.dateAt m := by
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 := List.getElem?_eq_getElem (show m < r.cs.length by omega)
  rw [dateAt_succ h1]
  obtain ⟨j1, j2⟩ := List.getElem?_eq_some_iff.1 hj
  rcases Nat.lt_or_ge j m with h' | h'
  · have := (List.pairwise_iff_getElem.1 hr.order j m j1 (by omega) h').1
    rwa [j2] at this
  · obtain rfl : j = m := by omega
    rw [j2]

theorem dateAt_next (hr : r.Right Z W S κ₀) {m : ℕ} {c : ℕ × Cmd A.Cap} (hm : r.cs[m]? = some c) : r.dateAt m ≤ c.1 := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hm
  cases m with
  | zero => exact (hr.inside c (List.mem_of_getElem? hm)).1
  | succ m =>
    rw [dateAt_succ (List.getElem?_eq_getElem (show m < r.cs.length by omega))]
    have := (List.pairwise_iff_getElem.1 hr.order m (m + 1) (by omega) h1 (by omega)).1
    rwa [h2] at this

/-- Two event commands have two dates. -/
theorem event_rise (hr : r.Right Z W S κ₀) {m m' a b : ℕ} {e e' : Ev} (hm : r.cs[m]? = some (a, .event e)) (hm' : r.cs[m']? = some (b, .event e')) (h : m < m') : a < b := by
  have s := Place.dated_rise (I := r.I) (W := W) r.I.D₀ r.now
  rw [← hr.events, List.pairwise_filterMap] at s
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hm'
  have := List.pairwise_iff_getElem.1 s m m' h1 h2 h
  rw [e1, e2] at this
  exact this (a, e) rfl (b, e') rfl

/-- Every event of the group is a command. -/
theorem event_cmd (hr : r.Right Z W S κ₀) {u t : ℕ} (hu : r.I.D₀ ≤ u) (hut : u ≤ t) (ht : t ≤ r.now) {x : ℕ × Ev} (hx : x ∈ r.I.dated W u t) : ∃ j : ℕ, r.cs[j]? = some (x.1, Cmd.event x.2) := by
  have : x ∈ r.I.dated W r.I.D₀ r.now := by
    rw [Place.dated_cut hu (hut.trans ht), Place.dated_cut hut ht]
    exact List.mem_append_right _ (List.mem_append_left _ hx)
  rw [← hr.events] at this
  obtain ⟨⟨D, c⟩, h1, h2⟩ := List.mem_filterMap.1 this
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
  refine ⟨j, ?_⟩
  cases c with
  | event v => simp only [Cmd.event?, Option.map_some, Option.some.injEq] at h2; subst h2; exact hj
  | expose _ => simp [Cmd.event?] at h2
  | open_ _ _ => simp [Cmd.event?] at h2

/-- **The next command is an event.** -/
theorem event_step (hr : r.Right Z W S κ₀) {m : ℕ} {v : Ev} (hm : r.cs[m]? = some (D, .event v)) : r.dateAt m < D ∧ r.I.dated W (r.dateAt m) D = [(D, v)] := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hm
  have ins := hr.inside _ (List.mem_of_getElem? hm)
  have me : (D, v) ∈ r.I.dated W r.I.D₀ r.now := by
    rw [← hr.events]; exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hm, rfl⟩
  have lt : r.dateAt m < D := by
    cases m with
    | zero => exact (Place.dated_in me).1
    | succ m =>
      have h3 := List.getElem?_eq_getElem (show m < r.cs.length by omega)
      rw [dateAt_succ h3]
      rcases hc : r.cs[m] with ⟨a, c⟩
      rw [hc] at h3
      cases c with
      | event e => exact event_rise hr h3 hm (Nat.lt_succ_self m)
      | expose _ | open_ _ _ =>
        have := (List.pairwise_iff_getElem.1 hr.order m (m + 1) (by omega) h1 (by omega)).2
        rw [h2, hc] at this; exact this rfl
  refine ⟨lt, ?_⟩
  obtain ⟨g1, g2⟩ := dateAt_ge hr h1.le
  have all : ∀ x ∈ r.I.dated W (r.dateAt m) D, x = (D, v) := fun x hx => by
    obtain ⟨j, hj⟩ := event_cmd hr g1 lt.le ins.2 hx
    obtain ⟨i1, i2⟩ := Place.dated_in hx
    rcases Nat.lt_trichotomy j m with h | rfl | h
    · have : x.1 ≤ r.dateAt m := dateAt_past hr hj h h1.le
      omega
    · rw [hm] at hj; cases x; cases hj; rfl
    · have : D < x.1 := event_rise hr hm hj h
      omega
  have mem : (D, v) ∈ r.I.dated W (r.dateAt m) D := by
    rw [Place.dated_cut g1 (lt.le.trans ins.2), Place.dated_cut lt.le ins.2] at me
    rcases List.mem_append.1 me with h | h
    · have := (Place.dated_in h).2; simp only at this; omega
    · rcases List.mem_append.1 h with h | h
      · exact h
      · have := (Place.dated_in h).1; simp only at this; omega
  have srt := Place.dated_rise (I := r.I) (W := W) (r.dateAt m) D
  rcases hL : r.I.dated W (r.dateAt m) D with _ | ⟨x, _ | ⟨y, L⟩⟩
  · rw [hL] at mem; exact absurd mem List.not_mem_nil
  · rw [all x (by rw [hL]; simp)]
  · have e1 := all x (by rw [hL]; simp)
    have e2 := all y (by rw [hL]; simp)
    rw [hL, List.pairwise_cons] at srt
    have := srt.1 y List.mem_cons_self
    rw [e1, e2] at this; exact absurd this (lt_irrefl _)

/-- **The next command is a change of the family.** -/
theorem change_step (hr : r.Right Z W S κ₀) {m : ℕ} {c : Cmd A.Cap} (hm : r.cs[m]? = some (D, c)) (hc : c.change = true) : r.dateAt m ≤ D ∧ r.I.dated W (r.dateAt m) D = [] := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hm
  have ins := hr.inside _ (List.mem_of_getElem? hm)
  have le : r.dateAt m ≤ D := dateAt_next hr hm
  refine ⟨le, List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := event_cmd hr (dateAt_ge hr h1.le).1 le ins.2 hx
  obtain ⟨i1, i2⟩ := Place.dated_in hx
  rcases Nat.lt_trichotomy j m with h | rfl | h
  · have : x.1 ≤ r.dateAt m := dateAt_past hr hj h h1.le
    omega
  · rw [hm] at hj; cases hj; simp [Cmd.change] at hc
  · obtain ⟨j1, j2⟩ := List.getElem?_eq_some_iff.1 hj
    have := (List.pairwise_iff_getElem.1 hr.order m j h1 j1 h).2
    rw [h2, j2] at this
    have : D < x.1 := this hc
    omega

/-- **After the last command until the present date.** -/
theorem rest_step (hr : r.Right Z W S κ₀) (hk : r.Upto k D) : r.dateAt k ≤ D ∧ r.I.dated W (r.dateAt k) D = [] := by
  have le : r.dateAt k ≤ D := by
    cases k with
    | zero => exact hk.le.2.1
    | succ k =>
      have h := List.getElem?_eq_getElem (show k < r.cs.length from hk.le.1)
      rw [dateAt_succ h]
      exact hk.past _ (List.mem_take_iff_getElem.2 ⟨k, by have := hk.le.1; omega, rfl⟩)
  refine ⟨le, List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := event_cmd hr (dateAt_ge hr hk.le.1).1 le hk.le.2.2 hx
  obtain ⟨i1, i2⟩ := Place.dated_in hx
  rcases Nat.lt_or_ge j k with h | h
  · have : x.1 ≤ r.dateAt k := dateAt_past hr hj h hk.le.1
    omega
  · obtain ⟨j1, j2⟩ := List.getElem?_eq_some_iff.1 hj
    have := (hk.future (x.1, .event x.2) (List.mem_drop_iff_getElem.2 ⟨j - k, by omega, by rw [← j2]; congr 1; omega⟩)).2 rfl
    simp only at this; omega

/-- The clock over a stretch of dates. -/
theorem loc_step {u t : ℕ} (h : r.I.D₀ ≤ u) (h' : u ≤ t) : r.I.loc W t = r.I.loc W u + (r.I.dated W u t).length := by
  rw [Place.loc_add h h', Place.dated_len h']

end Script

end RangeLIS.Curve.Ind
