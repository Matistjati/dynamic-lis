import RangeLIS.Short.GroupIntProg

/-!
# Short proof: lem:group-intervals, counting in the lists of one depth

* `long_few`: ordered intervals with inner ends are at most `n`; so the calls of lem:group-boxes and lem:group-points are short lists.
* `optT_refused`: the refusals that come back are those of the call.
* `bitRuns`, `bitBreaks`: the runs of all intervals and the breaks between them.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box Turn kids)

/-- The order of the present intervals. -/
def Bit.Before (S S' : Bit) : Prop := S.i ≤ S'.i ∧ S.b.z ≤ S'.a.z

theorem long_len {hi : ℤ} : ∀ {L : List Bit} {lo : ℤ}, lo ≤ hi → (∀ S ∈ L, lo ≤ S.a.z ∧ S.a.z < S.b.z ∧ S.b.z ≤ hi) → L.Pairwise Bit.Before → (L.length : ℤ) ≤ hi - lo
  | [], lo, h, _, _ => by simp; omega
  | S :: L, lo, h, H, o => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
    have a := H S List.mem_cons_self
    have := long_len (L := L) (lo := S.b.z) a.2.2 (fun S' h' => ⟨(o1 S' h').2, (H S' (List.mem_cons_of_mem _ h')).2⟩) o2
    push_cast [List.length_cons]; omega

/-- **Few long intervals.** -/
theorem long_few {α : Type} {n : ℕ} {L : List Bit} {U : List (Option α)} (H : ∀ S ∈ L, 0 ≤ S.a.z ∧ S.b.z ≤ n) (o : L.Pairwise Bit.Before) (h : List.Forall₂ (fun S u => ∀ x, u = some x → S.a.z + 1 < S.b.z) L U) : (there U).length ≤ n := by
  have k : (there U).length ≤ (L.filter fun S => decide (S.a.z + 1 < S.b.z)).length := by
    clear H o
    induction h with
    | nil => simp
    | @cons S u L U a _ ih =>
      cases u with
      | none => rw [there_none]; exact ih.trans ((List.sublist_cons_self S L).filter _).length_le
      | some x => rw [there_some, List.filter_cons_of_pos (by simpa using a x rfl), List.length_cons, List.length_cons]; omega
  have := long_len (hi := n) (lo := 0) (L := L.filter fun S => decide (S.a.z + 1 < S.b.z)) (by omega) (fun S h => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    have := H S h1
    have := of_decide_eq_true h2
    omega) (o.filter _)
  omega

theorem there_length {α : Type} (U : List (Option α)) : (there U).length ≤ U.length := List.length_filterMap_le _ _

theorem backT_refused {α β : Type} : ∀ (U : List (Option α)) (B : List (Option β)), (backT U B).val.countP (fun o => decide (o.isSome ∧ o.bind id = none)) ≤ B.countP Option.isNone
  | [], B => by simp [backT]
  | none :: U, B => by have := backT_refused U B; simpa [backT] using this
  | some a :: U, [] => by simp [backT]
  | some a :: U, b :: B => by
    have := backT_refused U B
    simp only [backT, val_bind, val_pure, List.countP_cons]
    cases b with
    | none => rw [if_pos (by simp), if_pos (by simp)]; omega
    | some v => rw [if_neg (by simp), if_neg (by simp)]; omega

/-- **The refusals that come back** are those of the call. -/
theorem optT_refused {α β : Type} {f : List α → Steps (List (Option β))} {U : List (Option α)} {c : ℕ} (h : there U ≠ [] → (f (there U)).val.countP Option.isNone ≤ c) : (optT f U).val.countP (fun o => decide (o.isSome ∧ o.bind id = none)) ≤ c := by
  have s1 := (someT_spec U).1
  unfold optT
  simp only [val_bind, s1]
  cases e : there U with
  | nil =>
    refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [List.countP_eq_zero]
    intro o ho
    simp only [val_mapL, List.mem_map] at ho
    obtain ⟨_, -, rfl⟩ := ho; simp
  | cons a A =>
    have := h (by simp [e])
    rw [e] at this
    simp only [val_bind]
    exact (backT_refused _ _).trans this

/-! ### Runs -/

def bitRuns (L : List Bit) : ℕ := (L.map fun S => S.runs.length).sum
def bitBreaks (L : List Bit) : ℕ := (L.map fun S => S.runs.length - 1).sum

theorem bitRuns_eq : ∀ {L : List Bit}, (∀ S ∈ L, 1 ≤ S.runs.length) → bitRuns L = bitBreaks L + L.length
  | [], _ => rfl
  | S :: L, h => by
    have := bitRuns_eq fun S hS => h S (List.mem_cons_of_mem _ hS)
    have := h S List.mem_cons_self
    simp only [bitRuns, bitBreaks, List.map_cons, List.sum_cons, List.length_cons] at *; omega

/-- The runs of the questions that are there. -/
theorem quest_runs {L : List Bit} {V : List (Option Quest)} (h : List.Forall₂ (fun S u => ∀ x, u = some x → x.runs = S.runs) L V) : ((there V).map fun q => q.runs.length).sum ≤ bitRuns L := by
  induction h with
  | nil => simp
  | @cons S u L V a _ ih =>
    unfold bitRuns at ih ⊢
    cases u with
    | none => rw [there_none, List.map_cons, List.sum_cons]; omega
    | some x => rw [there_some, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, a x rfl]; omega

theorem constOf_none : ∀ {P : List Piece}, 1 ≤ P.length → constOf P = none → 1 ≤ P.length - 1
  | [], h, _ => by simp at h
  | [p], _, h => by simp [constOf] at h
  | p :: q :: P, _, _ => by simp

/-- **The intervals that are cut**: those with a break, and the refused boxes. -/
theorem split_few {L : List Bit} {O : List (Option (Option ℤ))} {T : List (Turn Bit (List Piece) Unit)}
    (h : List.Forall₂ (fun S (x : Option (Option ℤ) × Turn Bit (List Piece) Unit) => x.2.isSplit = true → 1 ≤ S.runs.length - 1 ∨ (x.1.isSome ∧ x.1.bind id = none)) L (List.zip O T)) (e : O.length = T.length) :
    T.countP Turn.isSplit ≤ bitBreaks L + O.countP fun o => decide (o.isSome ∧ o.bind id = none) := by
  induction L generalizing O T with
  | nil =>
    cases O with
    | nil => obtain rfl := List.length_eq_zero_iff.1 e.symm; simp
    | cons o O => cases T with
      | nil => simp at e
      | cons t T => cases h
  | cons S L ih =>
    cases O with
    | nil => cases h
    | cons o O => cases T with
      | nil => cases h
      | cons t T =>
        rw [List.zip_cons_cons] at h
        cases h with
        | cons a b =>
          have := ih b (by simpa using e)
          simp only [List.countP_cons, bitBreaks, List.map_cons, List.sum_cons] at this ⊢
          by_cases c : t.isSplit = true
          · rcases a c with a | a
            · simp only [if_pos c]; split_ifs <;> omega
            · simp only [if_pos c, if_pos (decide_eq_true a)]; omega
          · simp only [if_neg c]; omega

end RangeLIS.Short.Grp
