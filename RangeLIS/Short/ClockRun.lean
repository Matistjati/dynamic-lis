import RangeLIS.Short.ClockBuild

/-!
# Short proof, the clock: all moments of the life of a group

**Paper:** `sec:periods`, `lem:units`, `lem:suspend`, `lem:structure-time` ("at each date every present calculation has the desk of the last save").

`clock_ok`: after every number of commands the units of the group are as `Tree.Ok`, `StartOk` say.  **`jobs_ok`**: everything that was ever built had a right life, within its lifetime; so the contracts of the units can be used for all of them.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {u b : ℕ} {W : Truth} {r : Life} {k : ℕ}

/-! ### One command of the parent -/

theorem date_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.date (k + 1) = c.1 := by
  unfold Life.date; rw [List.take_add_one, h]; simp

theorem saved_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.saved (k + 1) = if c.2.isRenew then c.1 else r.saved k := by
  unfold Life.saved; rw [List.take_add_one, h, List.filter_append]
  cases q : c.2.isRenew <;> simp [q]

theorem fin_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.fin (k + 1) ↔ c.2 = .finish := by
  unfold Life.fin; rw [List.take_add_one, h]; exact ended_push

theorem date_zero : r.date 0 = r.G.I.D₀ := rfl

theorem date_mem (h : 1 ≤ k) (h' : k ≤ r.cs.length) : ∃ c, r.cs[k - 1]? = some c ∧ r.date k = c.1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨r.cs[j], List.getElem?_eq_getElem (by omega), date_succ (List.getElem?_eq_getElem (by omega))⟩

/-- The dates do not fall. -/
theorem date_le (hr : r.Right W) {j : ℕ} {c : ℕ × Cmd} (hc : r.cs[j]? = some c) (h : k ≤ j) : r.G.I.D₀ ≤ r.date k ∧ r.date k ≤ c.1 ∧ (c.2.event?.isSome → r.date k < c.1) := by
  obtain ⟨hj, hc'⟩ := List.getElem?_eq_some_iff.1 hc
  have mem : c ∈ r.cs := hc' ▸ List.getElem_mem hj
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [date_zero]
    refine ⟨le_rfl, (hr.inside c mem).1, fun q => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 q
    have : (c.1, v) ∈ evs r.cs := List.mem_filterMap.2 ⟨c, mem, by rw [hv]; rfl⟩
    rw [Right.evs hr] at this
    exact (Place.dated_in this).1
  · obtain ⟨c₀, h1, h2⟩ := date_mem (r := r) hk (by omega)
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
    have := List.pairwise_iff_getElem.1 hr.order (k - 1) j h3 hj (by omega)
    rw [h4, hc'] at this
    rw [h2]
    exact ⟨(hr.inside c₀ (h4 ▸ List.getElem_mem h3)).1, this⟩

theorem date_now (hr : r.Right W) (hk : k ≤ r.cs.length) : r.G.I.D₀ ≤ r.date k ∧ r.date k ≤ r.now := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact ⟨le_rfl, hr.span.1⟩
  · obtain ⟨c, h1, h2⟩ := date_mem h hk
    rw [h2]; exact hr.inside c (List.mem_of_getElem? h1)

/-- The events until the date of the command `k`, and what happens at the next command. -/
theorem evs_take (hr : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length → evs (r.cs.take k) = r.G.I.dated W r.G.I.D₀ (r.date k)
  | 0, _ => by rw [date_zero, Place.dated_birth]; rfl
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨c, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    have ih := evs_take hr (Nat.le_of_succ_le hk)
    obtain ⟨n0, n1⟩ := date_now hr (Nat.le_of_succ_le hk)
    obtain ⟨n2, n3⟩ := date_now hr hk
    have dk := date_succ hc
    have le := (date_le hr hc le_rfl).2.1
    have t : r.cs.take (k + 1) = r.cs.take k ++ [c] := by rw [List.take_add_one, hc]; rfl
    have e : evs (r.cs.take k) ++ ((c.2.event?.map fun v => (c.1, v)).toList ++ evs (r.cs.drop (k + 1))) = r.G.I.dated W r.G.I.D₀ (r.date k) ++ (r.G.I.dated W (r.date k) c.1 ++ r.G.I.dated W c.1 r.now) := by
      rw [← Place.dated_cut (by omega) (by omega), ← Place.dated_cut n0 n1, ← Right.evs hr, ← List.append_assoc, ← evs_push, ← t]
      unfold evs; rw [← List.filterMap_append, List.take_append_drop]
    rw [ih] at e
    have e := congrArg (List.filter fun v => decide (v.1 ≤ c.1)) (List.append_cancel_left e)
    rw [List.filter_append, List.filter_append] at e
    have f1 : (c.2.event?.map fun v => (c.1, v)).toList.filter (fun v => decide (v.1 ≤ c.1)) = (c.2.event?.map fun v => (c.1, v)).toList := by cases c.2.event? <;> simp
    have f2 : (evs (r.cs.drop (k + 1))).filter (fun v => decide (v.1 ≤ c.1)) = [] := by
      refine List.filter_eq_nil_iff.2 fun v hv => ?_
      obtain ⟨c', hc', hv⟩ := List.mem_filterMap.1 hv
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hc'
      rw [List.getElem?_drop] at hj
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
      have := (date_le hr hj (k := k + 1) (by omega)).2.2 (by rw [hw]; rfl)
      rw [dk] at this; simpa using this
    have f3 : (r.G.I.dated W (r.date k) c.1).filter (fun v => decide (v.1 ≤ c.1)) = r.G.I.dated W (r.date k) c.1 := List.filter_eq_self.2 fun v hv => by simpa using (Place.dated_in hv).2
    have f4 : (r.G.I.dated W c.1 r.now).filter (fun v => decide (v.1 ≤ c.1)) = [] := List.filter_eq_nil_iff.2 fun v hv => by simpa using (Place.dated_in hv).1
    rw [f1, f2, f3, f4, List.append_nil, List.append_nil] at e
    rw [t, evs_push, ih, dk, e, ← Place.dated_cut n0 le]

theorem dated_next (hr : r.Right W) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : r.G.I.dated W (r.date k) c.1 = (c.2.event?.map fun v => (c.1, v)).toList := by
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have h1 := evs_take hr (Nat.succ_le_of_lt hk)
  have le := date_le hr hc le_rfl
  rw [date_succ hc, List.take_add_one, hc, show (some c).toList = [c] from rfl, evs_push, evs_take hr hk.le, Place.dated_cut le.1 le.2.1] at h1
  exact (List.append_cancel_left h1).symm

/-- After `finish` comes `renew`, at the same date. -/
theorem fin_next (hr : r.Right W) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : (r.fin k → c = (r.date k, .renew)) ∧ (c.2 = .renew → r.fin k ∧ r.date k = c.1) := by
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact (not_ended_nil h).elim
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : r.cs[j]? = some r.cs[j] := List.getElem?_eq_getElem (by omega)
    have h1 := (fin_succ hj).1 h
    have h2 : r.cs[j]? = some (r.cs[j].1, .finish) := by rw [hj, ← h1]
    have := (hr.finish j _ h2).2 (by omega)
    rw [hc] at this
    rw [date_succ hj]; exact Option.some.inj this
  · intro h
    obtain ⟨h1, h2⟩ := hr.renew k c.1 (by rw [hc, ← h])
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    exact ⟨(fin_succ h2).2 rfl, (date_succ h2).trans rfl⟩

/-! ### All moments -/

theorem Real.of (hr : r.Right W) : Real W r.G := ⟨hr.seed, hr.place, hr.srcs, hr.few⟩

/-- **The state of the group** after `k` commands. -/
structure State.Ok (u : ℕ) (W : Truth) (r : Life) (k : ℕ) (s : State) : Prop where
  save : s.save = r.saved k
  tree : s.tree.Ok u W r.G (r.saved k) (r.date k) (r.fin k) r.G.I.d r.G.I.e
  start : ∀ U, s.start = some U → StartOk u W r.G (r.saved k) (r.date k) (r.fin k) U
  some : s.start = none ↔ r.G.src = []

theorem prop_fin {p q : Prop} (h : p ↔ q) : p = q := propext h

theorem clock_succ {R : Rule} {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : clock R r (k + 1) = State.step R r.G (clock R r k) c := by
  unfold clock; rw [List.take_add_one, hc]; simp

/-- **At each moment**: every unit in use is within its lifetime, is told of all its events, and has the desk of the last save. -/
theorem clock_ok (hW : W.Ok b) (hu : 1 ≤ u) (hr : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length → (clock (paper u) r k).Ok u W r k
  | 0, _ => by
    have R := Real.of hr
    have f : r.fin 0 = False := prop_fin ⟨fun h => not_ended_nil h, fun h => h.elim⟩
    have h1 : r.G.I.D₀ ≤ W.es.length := hr.place.birth
    refine ⟨rfl, ?_, fun U hU => ?_, ?_⟩
    · rw [f]
      exact build_ok hW hu R le_rfl h1 _ le_rfl R.place.labels.2.1 le_rfl (by have := R.place.labels.2.1; omega) hr.list
    · rw [f]
      change (if r.G.src = [] then none else some (startOf r.G r.G.I.D₀ r.G.Z)) = some U at hU
      split_ifs at hU
      rw [← Option.some.inj hU]; exact start_ok hu R le_rfl h1 hr.list
    · show (if r.G.src = [] then none else some _) = none ↔ _
      split_ifs with h <;> simp [h]
  | k + 1, hk => by
    have R := Real.of hr
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    have ih := clock_ok hW hu hr (Nat.le_of_succ_le hk)
    have le := date_le hr hc le_rfl
    have le' : D' ≤ W.es.length := (hr.inside _ (List.mem_of_getElem? hc)).2.trans hr.span.2
    have nx := dated_next hr hc
    have fn := fin_next hr hc
    rw [clock_succ hc]
    obtain ⟨s, hs⟩ : ∃ s, s = clock (paper u) r k := ⟨_, rfl⟩
    rw [← hs] at ih ⊢
    have none_map : ∀ f : Part → Part, s.start.map f = none ↔ r.G.src = [] := fun f => by rw [Option.map_eq_none_iff]; exact ih.some
    cases c with
    | event v =>
      have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
      have f' : r.fin (k + 1) = False := prop_fin ⟨fun h => (by cases (fin_succ hc).1 h), fun h => h.elim⟩
      have t := ih.tree; have st := ih.start
      rw [f] at t; simp only [f] at st
      refine ⟨by rw [saved_succ hc]; exact ih.save, ?_, fun U hU => ?_, none_map _⟩
      · rw [saved_succ hc, date_succ hc, f']
        show (s.tree.event (paper u) s.save D' v).Ok _ _ _ _ _ _ _ _
        rw [ih.save]; exact t.event hW (le.2.2 rfl) le' le.1 nx
      · obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hU
        rw [saved_succ hc, date_succ hc, f', ih.save]
        exact (st V hV).event hW (le.2.2 rfl) le' nx
    | finish =>
      have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
      have f' : r.fin (k + 1) = True := prop_fin ⟨fun _ => trivial, fun _ => (fin_succ hc).2 rfl⟩
      have t := ih.tree; have st := ih.start
      rw [f] at t; simp only [f] at st
      refine ⟨by rw [saved_succ hc]; exact ih.save, ?_, fun U hU => ?_, none_map _⟩
      · rw [saved_succ hc, date_succ hc, f']
        show (s.tree.finish (paper u) s.save D').Ok _ _ _ _ _ _ _ _
        rw [ih.save]; exact (t.wait le.2.1 le' le.1 nx).finish hW
      · obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hU
        rw [saved_succ hc, date_succ hc, f', ih.save]
        exact ((st V hV).wait le.2.1 le' nx).finish hW
    | renew =>
      obtain ⟨g1, g2⟩ := fn.2 rfl
      have f : r.fin k = True := prop_fin ⟨fun _ => trivial, fun _ => g1⟩
      have f' : r.fin (k + 1) = False := prop_fin ⟨fun h => (by cases (fin_succ hc).1 h), fun h => h.elim⟩
      have t := ih.tree; have st := ih.start
      rw [f, show r.date k = D' from g2] at t; simp only [f, show r.date k = D' from g2] at st
      refine ⟨by rw [saved_succ hc]; rfl, ?_, fun U hU => ?_, none_map _⟩
      · rw [saved_succ hc, date_succ hc, f']; exact t.renew hW hu R le'
      · obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hU
        rw [saved_succ hc, date_succ hc, f']; exact (st V hV).renew hW hu R le'

end RangeLIS.Short.Clock
