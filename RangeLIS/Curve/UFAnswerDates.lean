import RangeLIS.Curve.UFAnswerList
import RangeLIS.Curve.CInvE

/-!
# Periods, keys, and the number of commands

**Paper:** `lem:regions`.

`period_key`: a date of a period has a key at which this period is the present one, also for a period of the past.  `few_cmds`: a life has at most two commands for each event of the file, and one more.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.PaperText.Below (Ev evsAt)
open RangeLIS.Curve.Ind

variable {A : Maker} {Z : Spec A} {W : Ind.Truth} {r : Script A} {S κ₀ k D π π' t : ℕ}

/-- The dates of the changes rise. -/
theorem starts_rise (hr : r.Right Z W S κ₀) (k : ℕ) : (r.starts k).Pairwise (· < ·) := by
  unfold Script.starts
  rw [List.pairwise_map, List.pairwise_filter]
  exact (hr.order.sublist (List.take_sublist _ _)).imp fun h c _ => h.2 c

/-- In a rising list the entries up to the key of a date between two neighbours are those up to the first of them. -/
theorem per_at {L : List ℕ} (h : L.Pairwise (· < ·)) {m : ℕ} (hm : L[m]? = some π) (h1 : π ≤ t) (h2 : ∀ x, L[m + 1]? = some x → t ≤ x) : perOf L (keyOf π t) = π := by
  obtain ⟨m1, hπ⟩ := List.getElem?_eq_some_iff.1 hm
  have e : L.filter (fun x => decide (2 * x + 1 ≤ keyOf π t)) = L.take (m + 1) := by
    conv_lhs => rw [← List.take_append_drop (m + 1) L]
    rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 hx
      have a := h2 _ (List.getElem?_eq_getElem (show m + 1 < L.length by omega))
      have b : L[m + 1] ≤ L[m + 1 + i] := by
        rcases Nat.eq_zero_or_pos i with rfl | q
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.1 h (m + 1) (m + 1 + i) (by omega) (by omega) (by omega)).le
      have c := List.pairwise_iff_getElem.1 h m (m + 1) (by omega) (by omega) (by omega)
      have b : L[m + 1] ≤ L[i + (m + 1)] := by simpa only [Nat.add_comm] using b
      unfold keyOf
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx
      have a : L[i] ≤ L[m] := by
        rcases Nat.lt_or_ge i m with q | q
        · exact (List.pairwise_iff_getElem.1 h i m (by omega) (by omega) q).le
        · have : i = m := by omega
          subst this; exact le_rfl
      unfold keyOf
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
  unfold perOf
  rw [e, List.take_succ_eq_append_getElem m1, List.getLast?_concat, hπ]; rfl

/-- **A date of a period.** -/
theorem period_key (hr : r.Right Z W S κ₀) (hk : r.Upto k D) (hp : r.Period k D π π') (h1 : π ≤ t) (h2 : t ≤ π') : (π ∈ r.starts k ∧ r.I.D₀ ≤ π ∧ t ≤ D) ∧ keyOf π t ≤ keyAt r k D ∧ perOf (r.starts k) (keyOf π t) = π := by
  obtain ⟨m, e1, rfl⟩ := hp
  have mem := List.mem_of_getElem? e1
  have le : ∀ x ∈ r.starts k, r.I.D₀ ≤ x ∧ x ≤ D := fun x hx => by
    obtain ⟨i, hi, c, e, -⟩ := mem_starts.1 hx
    exact ⟨(hr.inside _ (List.mem_of_getElem? e)).1, past_at hk hi e⟩
  have tD : t ≤ D := by
    rcases e : (r.starts k)[m + 1]? with _ | x
    · rw [e] at h2; exact h2
    · rw [e] at h2; exact h2.trans (le x (List.mem_of_getElem? e)).2
  refine ⟨⟨mem, (le _ mem).1, tD⟩, ?_, per_at (starts_rise hr k) e1 h1 fun x e => by rw [e] at h2; exact h2⟩
  unfold keyOf keyAt
  split_ifs with a b
  · omega
  · -- `t = π`: if it is the present date, its family is the last one
    rcases tD.eq_or_lt with q | q
    · exfalso
      apply b
      rcases e : (r.starts k)[m + 1]? with _ | x
      · have l1 := (List.getElem?_eq_some_iff.1 e1).1
        have l2 := List.getElem?_eq_none_iff.1 e
        rw [List.getLast?_eq_getElem?, show (r.starts k).length - 1 = m by omega, e1, ← a, q]
      · obtain ⟨n1, n2⟩ := List.getElem?_eq_some_iff.1 e1
        obtain ⟨n3, n4⟩ := List.getElem?_eq_some_iff.1 e
        have := List.pairwise_iff_getElem.1 (starts_rise hr k) m (m + 1) n1 n3 (by omega)
        have := (le x (List.mem_of_getElem? e)).2
        omega
    · omega
  · omega
  · omega

/-- **The number of commands.** -/
theorem few_cmds (hr : r.Right Z W S κ₀) : r.cs.length ≤ 2 * W.es.length + 1 := by
  have e1 : ∀ L : List (ℕ × Cmd A.Cap), L.length = (L.filter fun c => c.2.change).length + (L.filterMap fun c => c.2.event?.map fun v => (c.1, v)).length := by
    intro L
    induction L with
    | nil => rfl
    | cons c L ih =>
      obtain ⟨d, c⟩ := c
      cases c <;> simp [List.filter_cons, List.filterMap_cons, Cmd.change, Cmd.event?, ih] <;> omega
  have e2 : (r.cs.filter fun c => c.2.change).length ≤ r.now + 1 := by
    have s := starts_rise hr r.cs.length
    have l : (r.starts r.cs.length).length = (r.cs.filter fun c => c.2.change).length := by unfold Script.starts; rw [List.length_map, List.take_length]
    rw [← l, ← List.length_range (n := r.now + 1)]
    have nd : (r.starts r.cs.length).Nodup := s.imp fun h => ne_of_lt h
    refine (nd.subperm fun x hx => ?_).length_le
    obtain ⟨i, -, c, e, -⟩ := mem_starts.1 hx
    exact List.mem_range.2 (Nat.lt_succ_of_le (hr.inside _ (List.mem_of_getElem? e)).2)
  have e3 : (r.I.dated W r.I.D₀ r.now).length ≤ W.es.length := by
    rw [Comp.dated_length hr.span.1]
    unfold Ind.Place.own
    refine (List.length_filter_le _ _).trans ?_
    unfold evsAt
    split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
  rw [e1 r.cs, hr.events]
  have := hr.span.2
  omega

end RangeLIS.Curve.Quest
