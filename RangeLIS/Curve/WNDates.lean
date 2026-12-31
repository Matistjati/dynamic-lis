import RangeLIS.Curve.WNDefs
import RangeLIS.Curve.WNSums
import RangeLIS.Curve.WCPart

/-!
# Commands and dates; references of a term

**Paper:** `lem:layer-solvers`.

* `event_at`: an event command at the date `v + 1`: the state after it has exactly this present date, and the event is seen in the file.
* `event_dates`: different event commands have different dates.
* `serves_birth`, `serves_at`: the dates at which a generation serves.
* `refOf_eq`, `refOf_mono`, `topOf_mono`: references only grow.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (Ev evsAt)

variable {A : Maker} {Z : Spec A} {W : Truth} {r : Script A} {S κ₀ k D : ℕ}

/-! ### Commands -/

/-- The dates of the events rise. -/
theorem dated_sorted (W : Truth) (I : Place) (u t : ℕ) : (I.dated W u t).Pairwise fun x y => x.1 < y.1 := by
  unfold Place.dated
  rw [List.pairwise_flatMap]
  constructor
  · intro D _
    have len : (I.own W (D - 1) D).length ≤ 1 := by
      unfold Place.own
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

/-- Two event commands have two dates. -/
theorem event_dates (hr : r.Right Z W S κ₀) {m m' a b : ℕ} {e e' : Ev} (hm : r.cs[m]? = some (a, .event e)) (hm' : r.cs[m']? = some (b, .event e')) (h : m < m') : a < b := by
  have s := dated_sorted W r.I r.I.D₀ r.now
  rw [← hr.events, List.pairwise_filterMap] at s
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hm'
  have := List.pairwise_iff_getElem.1 s m m' h1 h2 h
  rw [e1, e2] at this
  exact this (a, e) rfl (b, e') rfl

/-- **An event command**: its state, its date, and the event in the file. -/
theorem event_at (hr : r.Right Z W S κ₀) (hk : r.Upto k D) {m v : ℕ} {e : Ev} (hmk : m < k) (hm : r.cs[m]? = some (v + 1, .event e)) :
    r.Upto (m + 1) (v + 1) ∧ (r.I.D₀ ≤ v ∧ v + 1 ≤ D) ∧ ∀ b : Box, b.Sees e.c.2 → 1 ≤ r.I.seen W b v := by
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hm
  have me : (v + 1, Cmd.event e) ∈ r.cs := List.mem_of_getElem? hm
  have dt : (v + 1, e) ∈ r.I.dated W r.I.D₀ r.now := by
    rw [← hr.events]; exact List.mem_filterMap.2 ⟨_, me, rfl⟩
  unfold Place.dated at dt
  obtain ⟨D', d1, d2⟩ := List.mem_flatMap.1 dt
  obtain ⟨v', d3, d4⟩ := List.mem_map.1 d2
  obtain ⟨rfl, rfl⟩ : D' = v + 1 ∧ v' = e := by cases d4; exact ⟨rfl, rfl⟩
  rw [List.mem_range'_1] at d1
  have le : v + 1 ≤ D := hk.past _ (List.mem_take_iff_getElem.2 ⟨m, by omega, by rw [e1]⟩)
  refine ⟨⟨⟨by omega, by omega, le.trans hk.le.2.2⟩, fun c hc => ?_, fun c hc => ?_⟩, ⟨by omega, le⟩, fun b hb => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < m + 1 by omega) with q | rfl
    · have := (List.pairwise_iff_getElem.1 hr.order i m (by omega) h1 q).1
      rw [e1] at this; exact this
    · rw [e1]
  · obtain ⟨i, hi', rfl⟩ := List.mem_drop_iff_getElem.1 hc
    have hi : m + 1 + i < r.cs.length := by omega
    have o := (List.pairwise_iff_getElem.1 hr.order m (m + 1 + i) h1 hi (by omega)).1
    rw [e1] at o
    refine ⟨o, fun ch => ?_⟩
    obtain ⟨b, c, hbc⟩ : ∃ b c, r.cs[m + 1 + i] = (b, Cmd.event c) := by
      rcases hx : r.cs[m + 1 + i] with ⟨b, c⟩
      rw [hx] at ch
      cases c with
      | event c => exact ⟨b, c, rfl⟩
      | expose _ => simp [Cmd.change] at ch
      | open_ _ _ => simp [Cmd.change] at ch
    rw [hbc]
    exact event_dates hr hm (e' := c) ((List.getElem?_eq_getElem hi).trans (congrArg some hbc)) (by omega)
  · unfold Place.seen
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨by simpa using d3, decide_eq_true hb⟩)

/-- **A change of the family**: the state after it still has its date. -/
theorem change_at (hr : r.Right Z W S κ₀) {m a : ℕ} {c : Cmd A.Cap} (hc : c.change = true) (hm : r.cs[m]? = some (a, c)) : r.Upto (m + 1) a := by
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hm
  have me : (a, c) ∈ r.cs := List.mem_of_getElem? hm
  have ins := hr.inside _ me
  refine ⟨⟨by omega, ins.1, ins.2⟩, fun c' hc' => ?_, fun c' hc' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < m + 1 by omega) with q | rfl
    · have := (List.pairwise_iff_getElem.1 hr.order i m (by omega) h1 q).1
      rw [e1] at this; exact this
    · rw [e1]
  · obtain ⟨i, hi', rfl⟩ := List.mem_drop_iff_getElem.1 hc'
    have o := List.pairwise_iff_getElem.1 hr.order m (m + 1 + i) h1 (by omega) (by omega)
    rw [e1] at o
    exact ⟨o.1, fun _ => o.2 hc⟩

/-! ### Dates of a generation -/

variable {G : History} {w s : ℕ} {I : Place} {g : Gen}

/-- A generation serves at its birth. -/
theorem serves_birth (h : G.Good w) (hD : I.D₀ ≤ D) (hs : s ≤ I.loc W D) (hg : g ∈ G.V s) : I.Serving W G g D (I.date W g.birth) := by
  refine ⟨le_rfl, ?_⟩
  unfold Place.until_
  split_ifs with c
  · exact Place.date_le hD ((h.birth_le hg).trans hs)
  · obtain ⟨v, e, v1, v2⟩ := h.ends_exists hs hg c
    rw [h.last_ends e v2]
    exact Place.date_mono hD ((h.birth_le hg).trans v1.le) v2

/-- A generation serves at every date at which it is in use. -/
theorem serves_at (h : G.Good w) {t : ℕ} (h1 : I.D₀ ≤ t) (h2 : t ≤ D) (hg : g ∈ G.V (I.loc W t)) : I.Serving W G g D t := by
  have hl : I.loc W t ≤ I.loc W D := Place.loc_mono h1 h2
  refine ⟨Place.date_le h1 (h.birth_le hg), ?_⟩
  unfold Place.until_
  split_ifs with c
  · exact h2
  · obtain ⟨v, e, v1, v2⟩ := h.ends_exists hl hg c
    rw [h.last_ends e v2]
    obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) (h1.trans h2) v2
    by_contra k
    have := Place.loc_mono (W := W) (I := I) a1 (not_le.1 k).le
    omega

/-- The two ends of a life, on the clock. -/
theorem life_ends (h : G.Good w) (hD : I.D₀ ≤ D) (hs : s ≤ I.loc W D) (hg : g ∈ G.V s) :
    (I.D₀ ≤ I.date W g.birth ∧ I.loc W (I.date W g.birth) = g.birth) ∧ I.date W g.birth ≤ I.until_ W G g D ∧ I.until_ W G g D ≤ D ∧ I.loc W (I.until_ W G g D) = G.last g (I.loc W D) := by
  obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) hD ((h.birth_le hg).trans hs)
  refine ⟨⟨a1, a3⟩, (serves_birth h hD hs hg).2, ?_⟩
  unfold Place.until_
  split_ifs with c
  · exact ⟨le_rfl, by unfold History.last; rw [ite_eq_left c]⟩
  · obtain ⟨v, e, v1, v2⟩ := h.ends_exists hs hg c
    rw [h.last_ends e v2]
    obtain ⟨b1, b2, b3⟩ := Place.date_spec (I := I) (W := W) hD v2
    exact ⟨b2, b3⟩

/-! ### References -/

theorem refOf_eq {at_ : ℕ → ℕ} (h : StrictMono at_) {i v : ℕ} (h1 : at_ i ≤ v) (h2 : v < at_ (i + 1)) : refOf at_ v = at_ i := by
  classical
  unfold refOf
  refine le_antisymm ?_ (Nat.le_findGreatest h1 ⟨i, rfl⟩)
  obtain ⟨j, hj⟩ : ∃ j, at_ j = Nat.findGreatest (fun d => ∃ i, at_ i = d) v := Nat.findGreatest_spec (P := fun d => ∃ i, at_ i = d) h1 ⟨i, rfl⟩
  have hv := Nat.findGreatest_le (P := fun d => ∃ i, at_ i = d) v
  rw [← hj] at hv ⊢
  have : j < i + 1 := h.lt_iff_lt.1 (hv.trans_lt h2)
  exact h.monotone (by omega)

theorem refOf_le (at_ : ℕ → ℕ) (v : ℕ) : refOf at_ v ≤ v := by classical exact Nat.findGreatest_le v

theorem refOf_mono (at_ : ℕ → ℕ) : Monotone (refOf at_) := by
  classical exact fun _ _ h => Nat.findGreatest_mono_right _ h

theorem topOf_mono (ev last : ℕ → ℕ) (b : ℕ) : Monotone (topOf ev last b) := fun _ _ h => Finset.sup_mono (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

theorem topOf_congr {ev last last' : ℕ → ℕ} {b v : ℕ} (h : ∀ t, b ≤ t → t ≤ v → last t = last' t) : topOf ev last b v = topOf ev last' b v :=
  Finset.sup_congr rfl fun t ht => have ht := Finset.mem_Icc.1 (Finset.mem_filter.1 ht).1; h t ht.1 ht.2

theorem topOf_at (ev last : ℕ → ℕ) {b v : ℕ} (h : b ≤ v) : ∃ t, b ≤ t ∧ t ≤ v ∧ topOf ev last b v = last t := by
  obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup ((Finset.Icc b v).filter fun t => t = b ∨ 1 ≤ ev (t - 1)) ⟨b, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, h⟩, Or.inl rfl⟩⟩ last
  have ht := Finset.mem_Icc.1 (Finset.mem_filter.1 ht).1
  exact ⟨t, ht.1, ht.2, e⟩

theorem le_topOf (ev last : ℕ → ℕ) {b v t : ℕ} (h1 : b ≤ t) (h2 : t ≤ v) (h3 : t = b ∨ 1 ≤ ev (t - 1)) : last t ≤ topOf ev last b v := Finset.le_sup (f := last) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, h3⟩)

end RangeLIS.Curve.Ind
