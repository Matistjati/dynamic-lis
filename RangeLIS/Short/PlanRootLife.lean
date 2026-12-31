import RangeLIS.Short.ClaimsTop

/-!
# Short proof, composition 7: the life of the outermost group is right

**Paper:** `sec:periods`, `sec:epochs`.

Positions in the list of commands (`pos`), the numbers of events and saves (`rootCmds_events`, `rootCmds_renews`), and **`rootLife_right`**: so the claims of a group can be used for the outermost one.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed rootPlace)

variable {es : List Ev} {D e : ℕ}

theorem rootCmds_prefix {i : ℕ} : ∀ {m : ℕ}, i ≤ m → ∃ l, rootCmds es D e m = rootCmds es D e i ++ l
  | 0, h => ⟨[], by rw [Nat.le_zero.1 h]; rfl⟩
  | m + 1, h => by
    rcases Nat.lt_or_ge i (m + 1) with h1 | h1
    · obtain ⟨l, hl⟩ := rootCmds_prefix (m := m) (by omega : i ≤ m)
      exact ⟨l ++ _, by rw [rootCmds, hl, List.append_assoc]⟩
    · obtain rfl : i = m + 1 := by omega
      exact ⟨[], (List.append_nil _).symm⟩

theorem rootCmds_succ {i : ℕ} (h : e + i < es.length) : rootCmds es D e (i + 1) = rootCmds es D e i ++ rootStep D e i es[e + i] := by
  rw [rootCmds, List.getElem?_eq_getElem h]

/-- The commands of the event `i + 1` are at the positions after those of the first `i` events. -/
theorem rootCmds_at {i m : ℕ} (hi : i < m) (h : e + i < es.length) (j : ℕ) (hj : j < (rootStep D e i es[e + i]).length) :
    (rootCmds es D e m)[(rootCmds es D e i).length + j]? = (rootStep D e i es[e + i])[j]? := by
  obtain ⟨l, hl⟩ := rootCmds_prefix (es := es) (D := D) (e := e) (Nat.succ_le_of_lt hi)
  rw [hl, rootCmds_succ h, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left hj]

theorem rootCmds_dates : ∀ {m : ℕ}, ∀ c ∈ rootCmds es D e m, e < c.1 ∧ c.1 ≤ e + m
  | m + 1, c, hc => by
    rw [rootCmds, List.mem_append] at hc
    rcases hc with hc | hc
    · have := rootCmds_dates c hc; omega
    · have : c.1 = e + m + 1 := by
        cases h : es[e + m]? with
        | none => rw [h] at hc; cases hc
        | some v =>
          rw [h] at hc
          unfold rootStep at hc
          split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          · rcases hc with rfl | rfl | rfl <;> rfl
          · rw [hc]
      omega

theorem rootCmds_events : ∀ {m : ℕ}, e + m ≤ es.length → (rootCmds es D e m).countP (fun c => c.2.event?.isSome) = m
  | 0, _ => rfl
  | m + 1, h => by
    rw [rootCmds_succ (by omega), List.countP_append, rootCmds_events (by omega)]
    unfold rootStep; split_ifs <;> simp [Cmd.event?]

theorem rootCmds_renews : ∀ {m : ℕ}, e + m ≤ es.length → (rootCmds es D e m).countP (fun c => c.2.isRenew) = m / D
  | 0, _ => by simp [rootCmds]
  | m + 1, h => by
    rw [rootCmds_succ (by omega), List.countP_append, rootCmds_renews (by omega), Nat.succ_div]
    unfold rootStep
    by_cases h1 : D ∣ m + 1
    · rw [ite_eq_left h1, ite_eq_left (Nat.mod_eq_zero_of_dvd h1)]; simp [Cmd.isRenew]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (Nat.dvd_of_mod_eq_zero h)]; simp [Cmd.isRenew]

theorem rootCmds_finishes : ∀ {m : ℕ}, e + m ≤ es.length → (rootCmds es D e m).countP (fun c => c.2.isFinish) = m / D
  | 0, _ => by simp [rootCmds]
  | m + 1, h => by
    rw [rootCmds_succ (by omega), List.countP_append, rootCmds_finishes (by omega), Nat.succ_div]
    unfold rootStep
    by_cases h1 : D ∣ m + 1
    · rw [ite_eq_left h1, ite_eq_left (Nat.mod_eq_zero_of_dvd h1)]; simp [Cmd.isFinish]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (Nat.dvd_of_mod_eq_zero h)]; simp [Cmd.isFinish]

theorem rootCmds_hist : ∀ {m : ℕ}, e + m ≤ es.length →
    ((rootCmds es D e m).filterMap fun c => c.2.event?.map fun v => (c.1, v)) = (((es.drop e).take m).zipIdx (e + 1)).map fun x => (x.2, x.1)
  | 0, _ => by simp [rootCmds]
  | m + 1, h => by
    have h1 : m < (es.drop e).length := by rw [List.length_drop]; omega
    have h2 : ((rootStep D e m es[e + m]).filterMap fun c => c.2.event?.map fun v => (c.1, v)) = [(e + m + 1, es[e + m])] := by
      unfold rootStep; split_ifs <;> simp [Cmd.event?]
    rw [rootCmds_succ (by omega), List.filterMap_append, rootCmds_hist (by omega), h2, List.take_succ_eq_append_getElem h1, List.zipIdx_append, List.map_append]
    congr 1
    have : ((es.drop e).take m).length = m := by rw [List.length_take]; omega
    simp [this]
    omega

/-- After `finish` comes `renew`, and between two saves there is an event. -/
theorem rootCmds_finish : ∀ {m : ℕ}, e + m ≤ es.length → ∀ k d, (rootCmds es D e m)[k]? = some (d, .finish) →
    (rootCmds es D e m)[k + 1]? = some (d, .renew) ∧ ∀ c ∈ (rootCmds es D e m).take k, c.2.isRenew → c.1 < d
  | m + 1, h, k, d, hk => by
    rw [rootCmds_succ (by omega)] at hk ⊢
    obtain ⟨p, hp⟩ : ∃ p, p = (rootCmds es D e m).length := ⟨_, rfl⟩
    rcases Nat.lt_or_ge k p with h1 | h1
    · rw [List.getElem?_append_left (by omega)] at hk
      obtain ⟨a, b⟩ := rootCmds_finish (by omega) k d hk
      have h2 : k + 1 < p := by
        by_contra h2; rw [List.getElem?_eq_none (by omega)] at a; cases a
      rw [List.getElem?_append_left (by omega), List.take_append_of_le_length (by omega)]
      exact ⟨a, b⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [List.getElem?_append_right (by omega), show p + j - (rootCmds es D e m).length = j by omega] at hk
      rw [List.getElem?_append_right (by omega), show p + j + 1 - (rootCmds es D e m).length = j + 1 by omega]
      unfold rootStep at hk ⊢
      by_cases hd : (m + 1) % D = 0
      · rw [ite_eq_left hd] at hk ⊢
        match j, hk with
        | 1, hk =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, and_true] at hk
          subst hk
          refine ⟨rfl, fun c hc hr => ?_⟩
          rw [hp, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.mem_append] at hc
          rcases hc with hc | hc
          · have := (rootCmds_dates c hc).2; omega
          · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
            subst hc; cases hr
        | 0, hk => simp at hk
        | 2, hk => simp at hk
        | j + 3, hk => simp at hk
      · rw [ite_eq_right hd] at hk
        match j, hk with
        | 0, hk => simp at hk
        | j + 1, hk => simp at hk

theorem rootCmds_renew : ∀ {m : ℕ}, e + m ≤ es.length → ∀ k d, (rootCmds es D e m)[k]? = some (d, .renew) → 1 ≤ k ∧ (rootCmds es D e m)[k - 1]? = some (d, .finish)
  | m + 1, h, k, d, hk => by
    rw [rootCmds_succ (by omega)] at hk ⊢
    rcases Nat.lt_or_ge k (rootCmds es D e m).length with h1 | h1
    · rw [List.getElem?_append_left (by omega)] at hk ⊢
      exact rootCmds_renew (by omega) k d hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hk
      unfold rootStep at hk ⊢
      by_cases hd : (m + 1) % D = 0
      · rw [ite_eq_left hd] at hk ⊢
        match j, hk with
        | 2, hk =>
          refine ⟨by omega, ?_⟩
          rw [List.getElem?_append_right (by omega), show (rootCmds es D e m).length + 2 - 1 - (rootCmds es D e m).length = 1 by omega]
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, and_true] at hk ⊢
          exact hk
        | 0, hk => simp at hk
        | 1, hk => simp at hk
        | j + 3, hk => simp at hk
      · rw [ite_eq_right hd] at hk
        match j, hk with
        | 0, hk => simp at hk
        | j + 1, hk => simp at hk

theorem rootCmds_order : ∀ {m : ℕ}, e + m ≤ es.length → (rootCmds es D e m).Pairwise fun c c' => c.1 ≤ c'.1 ∧ (c'.2.event?.isSome → c.1 < c'.1)
  | 0, _ => List.Pairwise.nil
  | m + 1, h => by
    rw [rootCmds_succ (by omega), List.pairwise_append]
    refine ⟨rootCmds_order (by omega), ?_, fun c hc c' hc' => ?_⟩
    · unfold rootStep; split_ifs <;> simp [Cmd.event?]
    · have h1 := (rootCmds_dates c hc).2
      have h2 : c'.1 = e + m + 1 := by
        unfold rootStep at hc'
        split_ifs at hc' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        · rcases hc' with rfl | rfl | rfl <;> rfl
        · rw [hc']
      exact ⟨by omega, fun _ => by omega⟩

/-! ### The life is right -/

variable {W : Truth} {b m : ℕ} {N : Nums}

theorem root_pop' (hW : W.Ok b) (D : ℕ) : ((rootPlace W e).pop W D).card ≤ W.n := Curve.Ind.root_pop hW D

theorem rootLife_right (hW : W.Ok b) (h : e + m ≤ W.es.length) : (rootLife N W D e m).Right W where
  seed := rfl
  place := ⟨⟨le_rfl, Int.natCast_nonneg _, le_rfl⟩, ⟨le_rfl, Int.natCast_nonneg _, le_rfl⟩, by show e ≤ _; omega⟩
  list := rfl
  srcs := ⟨fun v hv => (List.not_mem_nil hv).elim, List.Pairwise.nil⟩
  few := by show _ * 0 ≤ _; omega
  span := ⟨Nat.le_add_right _ _, h⟩
  inside c hc := ⟨(rootCmds_dates c hc).1.le, (rootCmds_dates c hc).2⟩
  order := rootCmds_order h
  events := by
    show (List.filterMap _ (rootCmds W.es D e m)) = (rootPlace W e).dated W e (e + m)
    unfold Place.dated
    simp only [Curve.Ind.root_own hW]
    rw [rootCmds_hist h, Nat.add_sub_cancel_left, Curve.Ind.dated_eq W.es m e h]
  finish k d hk := by
    obtain ⟨h1, h2⟩ := rootCmds_finish h k d hk
    refine ⟨?_, fun _ => h1⟩
    have h3 : (rootLife N W D e m).saved k < d ∧ d ≤ e + m := by
      have h0 := rootCmds_dates _ (List.mem_of_getElem? hk)
      refine ⟨?_, h0.2⟩
      unfold Life.saved
      cases hl : (((rootLife N W D e m).cs.take k).filter fun c => c.2.isRenew).map Prod.fst |>.getLast? with
      | none => exact h0.1
      | some t =>
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hl)
        rw [List.mem_filter] at hc
        exact h2 c hc.1 hc.2
    rw [show (rootLife N W D e m).G.I = rootPlace W e from rfl, Curve.Ind.root_own hW, List.length_drop, List.length_take]
    omega
  renew k d hk := rootCmds_renew h k d hk

end RangeLIS.Short
