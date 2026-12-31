import RangeLIS.PaperText.EFile
import RangeLIS.Headline.BelowHalf

/-!
# `E*.lean`, part 29: `thm:below` (a section of an earlier version of the text), first half: operations, adversaries and runs as in the text, and their translation

Positions are `1..n`. `RangeLIS.Headline.BelowHalf` counts them from 0.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf RangeLIS.Steps

/-- `LIS(A[l..r])`: the greatest number of positions in `l..r` at which the array strictly increases -/
def lisT (A : ℕ → ℤ) (l r : ℕ) : ℕ := ((Finset.Icc l r).powerset.filter fun s => ∀ i ∈ s, ∀ j ∈ s, i < j → A i < A j).sup Finset.card

-- `A = 3, 1, 2, 2, 5`: the answer for `[1..5]` is 3, for `[3..4]` it is 1
example : lisT (fun i => [0, 3, 1, 2, 2, 5].getD i 0) 1 5 = 3 ∧ lisT (fun i => [0, 3, 1, 2, 2, 5].getD i 0) 3 4 = 1 := by decide

/-- the operations "assign an integer to a position" and "report `LIS(A[l..r])`" -/
inductive Op
  | assign (h : ℕ) (y : ℤ)
  | report (l r : ℕ)

def Op.In (n : ℕ) : Op → Prop
  | .assign h _ => 1 ≤ h ∧ h ≤ n
  | .report l r => 1 ≤ l ∧ l ≤ r ∧ r ≤ n

def Op.isAssign : Op → Bool
  | .assign _ _ => true
  | .report _ _ => false

/-- an adversary "chooses every operation from the answers reported so far": the newest first; `none` says that an assignment is done -/
abbrev Adversary := List (Option ℕ) → Op

/-- an operation that was done: the array before it, the answer, the steps -/
structure Done where
  op : Op
  arr : ℕ → ℤ
  ans : Option ℕ
  steps : ℕ

/-- **the first `t` operations** of the adversary against the program `S`, whose positions count from 0 -/
def play (S : Service (List Bool)) (adv : Adversary) : ℕ → S.State → (ℕ → ℤ) → List (Option ℕ) → List Done
  | 0, _, _, _ => []
  | t + 1, σ, A, seen =>
    match adv seen with
    | .assign h y => ⟨.assign h y, A, none, (S.assign σ (h - 1) y).cost⟩ :: play S adv t (S.assign σ (h - 1) y).val (Function.update A h y) (none :: seen)
    | .report l r => ⟨.report l r, A, some (S.ask σ (l - 1) (r - 1)).val, (S.ask σ (l - 1) (r - 1)).cost⟩ :: play S adv t σ A (some (S.ask σ (l - 1) (r - 1)).val :: seen)

/-- "all answers are right" -/
def AllRight (L : List Done) : Prop := ∀ e ∈ L, ∀ l r, e.op = .report l r → e.ans = some (lisT e.arr l r)

/-- the times of the assignments, in order -/
def assignTimes (L : List Done) : List ℕ := (L.filter fun e => e.op.isAssign).map Done.steps

/-! ### The translation -/

def toReq : Op → Req
  | .assign h y => .assign (h - 1) y
  | .report l r => .ask (l - 1) (r - 1)
def toReply : Option ℕ → Reply
  | none => .ack
  | some k => .len k
def ofReply : Reply → Option ℕ
  | .ack => none
  | .len k => some k
def toEvent (e : Done) : Event := ⟨toReq e.op, toReply e.ans, e.steps⟩
/-- the adversary for the library -/
def policy (adv : Adversary) : Policy := fun seen => some (toReq (adv (seen.map ofReply)))

theorem policy_valid {n : ℕ} {adv : Adversary} (h : ∀ seen, (adv seen).In n) : (policy adv).Valid n := by
  intro seen q hq
  rw [policy, Option.mem_def, Option.some.injEq] at hq
  subst hq
  have := h (seen.map ofReply)
  cases e : adv (seen.map ofReply) with
  | assign p y => rw [e] at this; simp only [Op.In] at this; simp only [toReq, Req.Valid]; omega
  | report l r => rw [e] at this; simp only [Op.In] at this; simp only [toReq, Req.Valid]; omega

theorem run_eq (S : Service (List Bool)) (adv : Adversary) : ∀ (t : ℕ) (σ : S.State) (A : ℕ → ℤ) (seen : List Reply),
    S.run (policy adv) t σ seen = (play S adv t σ A (seen.map ofReply)).map toEvent
  | 0, _, _, _ => rfl
  | t + 1, σ, A, seen => by
    simp only [Service.run, policy, play]
    cases e : adv (seen.map ofReply) with
    | assign h y =>
      simp only [toReq, Service.serve, val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero, List.map_cons]
      exact congrArg₂ _ rfl (run_eq S adv t _ (Function.update A h y) (.ack :: seen))
    | report l r =>
      simp only [toReq, Service.serve, val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero, List.map_cons]
      exact congrArg₂ _ rfl (run_eq S adv t _ A (.len _ :: seen))

/-- the LIS of the library on the array of the text -/
theorem rangeLis_eq {n : ℕ} (A : ℕ → ℤ) {l r : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ r) (h3 : r ≤ n) : rangeLis ((arr n A).map some) (l - 1) (r - 1) = lisT A l r := by
  have e : vals (seg ((arr n A).map some) (l - 1) (r - 1 + 1)) = (List.range' l (r + 1 - l)).map A := by
    rw [seg, ← List.map_take, ← List.map_drop, vals, List.filterMap_map]
    change List.filterMap some _ = _
    rw [List.filterMap_some]
    refine List.ext_getElem (by simp [arr]; omega) fun i i1 i2 => ?_
    simp only [arr, List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_range']
    congr 1; omega
  rw [rangeLis, e]
  have nd : (List.range' l (r + 1 - l)).Nodup := List.nodup_range'
  have so : (List.range' l (r + 1 - l)).Pairwise (· < ·) := List.pairwise_lt_range'
  have mem : ∀ i, i ∈ List.range' l (r + 1 - l) ↔ l ≤ i ∧ i ≤ r := fun i => by rw [List.mem_range'_1]; omega
  refine le_antisymm ?_ (Finset.sup_le fun s hs => ?_)
  · obtain ⟨s, s1, s2, s3⟩ := exists_lis ((List.range' l (r + 1 - l)).map A)
    obtain ⟨s', s4, rfl⟩ := List.sublist_map_iff.1 s1
    rw [List.pairwise_map] at s2
    rw [← s3, List.length_map, ← List.toFinset_card_of_nodup (nd.sublist s4)]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun i hi => Finset.mem_Icc.2 ((mem i).1 (s4.subset (List.mem_toFinset.1 hi))), fun i hi j hj ij => ?_⟩)
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hi)
    obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hj)
    have so' := so.sublist s4
    rcases lt_trichotomy x y with c | c | c
    · exact List.pairwise_iff_getElem.1 s2 x y hx hy c
    · subst c; exact absurd ij (lt_irrefl _)
    · exact absurd (List.pairwise_iff_getElem.1 so' y x hy hx c) (lt_asymm ij)
  · obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    have s1 := Finset.mem_powerset.1 s1
    have c : s.card = (((List.range' l (r + 1 - l)).filter fun i => i ∈ s).map A).length := by
      rw [List.length_map, ← List.toFinset_card_of_nodup (nd.filter _)]
      refine congrArg _ (Finset.ext fun i => ?_)
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem]
      exact ⟨fun h => ⟨Finset.mem_Icc.1 (s1 h), h⟩, fun h => h.2⟩
    rw [c]
    refine le_lis (List.filter_sublist.map A) ?_
    rw [List.pairwise_map]
    exact (so.filter _).imp_of_mem fun hi hj ij => s2 _ (by simpa using (List.mem_filter.1 hi).2) _ (by simpa using (List.mem_filter.1 hj).2) ij

/-- if the run says the same as the ideal one, all answers are right -/
theorem right_of_exact {n : ℕ} (S : Service (List Bool)) {adv : Adversary} (h : ∀ seen, (adv seen).In n) : ∀ (t : ℕ) (σ : S.State) (A : ℕ → ℤ) (seen : List Reply),
    ((play S adv t σ A (seen.map ofReply)).map toEvent).map Event.said = ideal (policy adv) t (arr n A) seen → AllRight (play S adv t σ A (seen.map ofReply))
  | 0, _, _, _, _ => fun e he => by cases he
  | t + 1, σ, A, seen, q => by
    have ok := h (seen.map ofReply)
    simp only [play, ideal, policy] at q ⊢
    cases e : adv (seen.map ofReply) with
    | assign p y =>
      rw [e] at q ok
      simp only [List.map_cons, List.cons.injEq, toReq, Req.after, Req.truth] at q ⊢
      have ih := right_of_exact S h t (S.assign σ (p - 1) y).val (Function.update A p y) (.ack :: seen) (by rw [arr_update ok.1]; exact q.2)
      intro x hx l r hl
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hl
      · exact ih x hx l r hl
    | report l r =>
      rw [e] at q ok
      simp only [List.map_cons, List.cons.injEq, toReq, Req.after, Req.truth, Event.said, toEvent, toReply, Prod.mk.injEq, Reply.len.injEq, true_and] at q ⊢
      have ih := right_of_exact S h t σ A (.len (S.ask σ (l - 1) (r - 1)).val :: seen) (by rw [q.1] at *; exact q.2)
      intro x hx l' r' hl
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hl
        exact congrArg some (q.1.trans (rangeLis_eq A ok.1 ok.2.1 ok.2.2))
      · exact ih x hx l' r' hl

/-! ### Times -/

/-- the first `k` assignments are the assignments of some first operations -/
theorem first_assigns : ∀ (L : List Done) (k : ℕ), ∃ i, (assignTimes L).take k = assignTimes (L.take i)
  | [], k => ⟨0, by simp [assignTimes]⟩
  | e :: L, k => by
    cases c : e.op.isAssign with
    | false =>
      obtain ⟨i, hi⟩ := first_assigns L k
      exact ⟨i + 1, by simpa [assignTimes, c] using hi⟩
    | true =>
      cases k with
      | zero => exact ⟨0, by simp [assignTimes]⟩
      | succ k =>
        obtain ⟨i, hi⟩ := first_assigns L k
        exact ⟨i + 1, by simpa [assignTimes, c] using hi⟩

theorem isAsk_toReq (o : Op) : (!(toReq o).isAsk) = o.isAssign := by cases o <;> rfl

theorem updSteps_eq (L : List Done) : updSteps (L.map toEvent) = (assignTimes L).sum ∧ numUpd (L.map toEvent) = (assignTimes L).length := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons e L ih =>
    have c := isAsk_toReq e.op
    unfold updSteps numUpd assignTimes at *
    simp only [List.map_cons, List.filter_cons, toEvent, c] at ih ⊢
    cases e.op.isAssign
    · simpa using ih
    · simpa using ih

/-- the two accounts of the library in the words of the text -/
theorem times_of_below {U : ℝ} (U0 : 0 ≤ U) {L : List Done} (h : Headline.Below U (L.map toEvent)) :
    (∀ k : ℕ, (((assignTimes L).take k).sum : ℝ) ≤ k * U) ∧ ∀ e ∈ L, ∀ l r, e.op = .report l r → (e.steps : ℝ) ≤ U := by
  refine ⟨fun k => ?_, fun e he l r hl => h.2 _ (List.mem_map.2 ⟨toEvent e, List.mem_filter.2 ⟨List.mem_map_of_mem he, by simp only [toEvent, hl]; rfl⟩, rfl⟩)⟩
  obtain ⟨i, hi⟩ := first_assigns L k
  have b := h.1 i
  rw [← List.map_take, (updSteps_eq _).1, (updSteps_eq _).2, ← hi] at b
  exact b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (List.length_take_le ..)) U0)

end E
end RangeLIS.PaperText
