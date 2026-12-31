import RangeLIS.Machine.Statement
import RangeLIS.InstanceRun
import RangeLIS.BelowHalf.Service
import DynLIS.Cube.Model

/-!
# The problem of `Statement.lean` is the right one

`lis`, `answer`, `update` and `Correct` of `RangeLIS/Machine/Statement.lean` are compared
* with a definition that uses positions and no lists: `lis_isGreatest`, `answer_isGreatest`: the answer to `(l, r)` is **the largest number of
  positions in `l … r` at which the array is filled and strictly increasing**;
* with the definitions of the step-counting theorems: `lis_eq` (`RangeLIS.lis`), `lis_eq_dyn` (`DynLIS.lis`), `answer_query` (`RangeLIS.rangeLis`),
  `update_all` (`opsApply`, for `CorridorWorst`), `update_all_dyn` (`DynLIS.applyOps`, for `CubeSpace`), `update_req` and `answer_req` (`BelowHalf`);
* `correct_iff`: `Correct` says that each answer is that for the array after all operations up to this one, this one included. From it
  `correct_iff_not_wrong` (the event of `CubeSpace`), `correct_of_ideal` (that of `BelowHalf`).
-/

set_option autoImplicit false

namespace RangeLIS.Final

/-! ### Positions -/

/-- At the positions `I` the array is filled, and strictly increasing. -/
def Increasing (A : List (Option ℤ)) (I : Finset ℕ) : Prop :=
  (∀ i ∈ I, ∃ x, A[i]? = some (some x)) ∧ ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x y, A[i]? = some (some x) → A[j]? = some (some y) → x < y

/-- A subsequence of the values that are there comes from a set of positions. -/
theorem positions_of_sublist {A : List (Option ℤ)} {l : List ℤ} (h : l.Sublist (A.filterMap id)) (inc : l.SortedLT) :
    ∃ I, Increasing A I ∧ I.card = l.length := by
  have h' : (l.map some).Sublist A := by
    obtain ⟨l', s, rfl⟩ := List.sublist_filterMap_iff.1 h
    have e : ∀ l' : List (Option ℤ), ((l'.filterMap id).map some).Sublist l' := by
      intro l'
      induction l' with
      | nil => simp
      | cons a l' ih =>
        cases a with
        | none => simpa using ih.trans (List.sublist_cons_self _ _)
        | some a => simpa using ih
    exact (e l').trans s
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1 h'
  have val : ∀ a, a < l.length → A[f a]? = some l[a]? := fun a ha => by rw [← hf a]; simp [ha]
  refine ⟨(Finset.range l.length).map f.toEmbedding, ⟨?_, ?_⟩, by simp⟩
  · simp only [Finset.mem_map, Finset.mem_range]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨l[a], by simpa [ha] using val a ha⟩
  · simp only [Finset.mem_map, Finset.mem_range]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ lt x y hx hy
    have lt' : a < b := f.lt_iff_lt.1 lt
    have hx' := (val a ha).symm.trans hx
    have hy' := (val b hb).symm.trans hy
    simp only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq] at hx' hy'
    rw [← hx', ← hy']
    exact inc.strictMono_get (show (⟨a, ha⟩ : Fin l.length) < ⟨b, hb⟩ from lt')

/-- And a set of positions gives a subsequence. -/
theorem sublist_of_positions {A : List (Option ℤ)} {I : Finset ℕ} (h : Increasing A I) :
    ∃ l : List ℤ, l.Sublist (A.filterMap id) ∧ l.SortedLT ∧ l.length = I.card := by
  let e := I.orderEmbOfFin rfl
  have m : ∀ a, e a ∈ I := fun a => I.orderEmbOfFin_mem rfl a
  choose v hv using fun a => h.1 (e a) (m a)
  refine ⟨List.ofFn v, ?_, ?_, by simp⟩
  · have : ((List.ofFn v).map some).Sublist A := by
      rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      have lt : ∀ a, e a < A.length := fun a => (List.getElem?_eq_some_iff.1 (hv a)).1
      have len : ((List.ofFn v).map some).length = I.card := by simp
      refine ⟨OrderEmbedding.ofStrictMono (fun a => ⟨e (a.cast len), lt _⟩) fun a b ab => ?_, fun a => ?_⟩
      · exact e.strictMono (show a.cast len < b.cast len from ab)
      · have := (List.getElem?_eq_some_iff.1 (hv (a.cast len))).2
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
        exact this.symm
    simpa using this.filterMap id
  · exact List.sortedLT_ofFn_iff.2 fun a b ab => h.2 _ (m a) _ (m b) (e.strictMono ab) _ _ (hv a) (hv b)

/-- The set of which `lis` takes the supremum has a largest element. -/
theorem lis_isGreatest' (A : List (Option ℤ)) :
    IsGreatest {k | ∃ l : List ℤ, l.Sublist (A.filterMap id) ∧ l.SortedLT ∧ l.length = k} (lis A) := by
  have ne : {k | ∃ l : List ℤ, l.Sublist (A.filterMap id) ∧ l.SortedLT ∧ l.length = k}.Nonempty := ⟨0, [], by simp, List.sortedLT_nil, rfl⟩
  have bdd : BddAbove {k | ∃ l : List ℤ, l.Sublist (A.filterMap id) ∧ l.SortedLT ∧ l.length = k} :=
    ⟨(A.filterMap id).length, by rintro _ ⟨l, h, -, rfl⟩; exact h.length_le⟩
  exact ⟨Nat.sSup_mem ne bdd, fun k hk => le_csSup bdd hk⟩

/-- **`lis` is the largest number of positions at which the array is filled and strictly increasing.** -/
theorem lis_isGreatest (A : List (Option ℤ)) : IsGreatest {k | ∃ I, Increasing A I ∧ I.card = k} (lis A) := by
  obtain ⟨⟨l, h1, h2, h3⟩, up⟩ := lis_isGreatest' A
  constructor
  · obtain ⟨I, hI, c⟩ := positions_of_sublist h1 h2; exact ⟨I, hI, c.trans h3⟩
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨l, a, b, c⟩ := sublist_of_positions hI; exact up ⟨l, a, b, c⟩

/-- **The answer to the query `(l, r)`** is the largest number of positions in `l … r` at which the array is filled and strictly increasing. -/
theorem answer_isGreatest (A : List (Option ℤ)) (l r : ℕ) :
    IsGreatest {k | ∃ I, (∀ i ∈ I, l ≤ i ∧ i ≤ r) ∧ Increasing A I ∧ I.card = k} (answer A (.query l r)) := by
  have get : ∀ i, ((A.take (r + 1)).drop l)[i]? = if l + i ≤ r then A[l + i]? else none := fun i => by
    rw [List.getElem?_drop, List.getElem?_take]
    exact if_congr Nat.lt_succ_iff rfl rfl
  obtain ⟨⟨I, hI, c⟩, up⟩ := lis_isGreatest ((A.take (r + 1)).drop l)
  constructor
  · have key : ∀ i ∈ I, l + i ≤ r := fun i hi => by
      obtain ⟨x, hx⟩ := hI.1 i hi
      rw [get] at hx; by_contra no; rw [ite_eq_right no] at hx; cases hx
    refine ⟨I.map (addLeftEmbedding l), ?_, ⟨?_, ?_⟩, by rw [Finset.card_map]; exact c⟩
    · simp only [Finset.mem_map, addLeftEmbedding_apply]
      rintro _ ⟨i, hi, rfl⟩; exact ⟨Nat.le_add_right _ _, key i hi⟩
    · simp only [Finset.mem_map, addLeftEmbedding_apply]
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨x, hx⟩ := hI.1 i hi
      exact ⟨x, by rwa [get, ite_eq_left (key i hi)] at hx⟩
    · simp only [Finset.mem_map, addLeftEmbedding_apply]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ lt x y hx hy
      exact hI.2 i hi j hj (by omega) x y (by rwa [get, ite_eq_left (key i hi)]) (by rwa [get, ite_eq_left (key j hj)])
  · rintro _ ⟨J, range, hJ, rfl⟩
    refine up ⟨J.image (· - l), ⟨?_, ?_⟩, Finset.card_image_of_injOn fun i hi j hj e => ?_⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨x, hx⟩ := hJ.1 i hi
      have := range i hi
      exact ⟨x, by rw [get, ite_eq_left (by omega), show l + (i - l) = i by omega]; exact hx⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ lt x y hx hy
      have := range i hi
      have := range j hj
      rw [get, ite_eq_left (by omega), show l + (i - l) = i by omega] at hx
      rw [get, ite_eq_left (by omega), show l + (j - l) = j by omega] at hy
      exact hJ.2 i hi j hj (by omega) x y hx hy
    · have := range i hi
      have := range j hj
      change i - l = j - l at e; omega

/-! ### The definitions of the step-counting theorems -/

theorem lis_eq (A : List (Option ℤ)) : lis A = RangeLIS.lis (RangeLIS.vals A) := by
  refine (lis_isGreatest' A).unique ⟨?_, ?_⟩
  · obtain ⟨l, h1, h2, h3⟩ := RangeLIS.exists_lis (RangeLIS.vals A)
    exact ⟨l, h1, List.sortedLT_iff_pairwise.2 h2, h3⟩
  · rintro _ ⟨l, h1, h2, rfl⟩; exact RangeLIS.le_lis h1 (List.sortedLT_iff_pairwise.1 h2)

theorem lis_eq_dyn (A : List (Option ℤ)) : lis A = DynLIS.lis (DynLIS.vals A) := lis_eq A

theorem answer_query (A : List (Option ℤ)) (l r : ℕ) : answer A (.query l r) = RangeLIS.rangeLis A l r := lis_eq _

/-- For `CorridorWorst`. -/
theorem update_all (A : List (Option ℤ)) (ops : List (ℕ × Option ℤ)) :
    ops.foldl (fun A o => update A (.assign o.1 o.2)) A = RangeLIS.opsApply A ops := rfl

/-- For `CubeSpace`. -/
theorem update_all_dyn (A : List (Option ℤ)) (ops : List (ℕ × ℤ)) :
    ops.foldl (fun A o => update A (.assign o.1 (some o.2))) A = DynLIS.applyOps A ops := rfl

/-! ### All answers are right -/

/-- The array after the operations `es`. -/
def after (A : List (Option ℤ)) (es : List Event) : List (Option ℤ) := es.foldl (fun A e => update A e.op) A

/-- **`Correct`, written out**: the answer to operation `k` is that for the array after the operations `0 … k`. -/
theorem correct_iff (ans : List (Option ℤ) → Op → ℕ) : ∀ (A : List (Option ℤ)) (es : List Event),
    Correct ans A es ↔ ∀ (k : ℕ) (e : Event), es[k]? = some e → e.out = (ans (after A (es.take (k + 1))) e.op : ℤ)
  | A, [] => by simp [Correct]
  | A, e :: es => by
    rw [Correct, correct_iff ans]
    constructor
    · rintro ⟨h0, h⟩ (_ | k) e' he
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; simpa [after] using h0
      · simpa [after] using h k e' (by simpa using he)
    · intro h
      exact ⟨by simpa [after] using h 0 e (by simp), fun k e' he => by simpa [after] using h (k + 1) e' (by simpa using he)⟩

/-- For `CubeSpace`: `answers` are the lengths of a run of `s` assignments against `policy`. -/
theorem correct_iff_not_wrong {A : List (Option ℤ)} {policy : List ℕ → ℕ × ℤ} {s : ℕ} {answers : List ℕ} {es : List Event}
    (len : answers.length = s) (len' : es.length = s)
    (h : ∀ (k : ℕ) (e : Event), es[k]? = some e → e.op = .assign (policy (answers.take k).reverse).1 (some (policy (answers.take k).reverse).2) ∧
      ∃ a, answers[k]? = some a ∧ e.out = (a : ℤ)) :
    Correct (fun A _ => lis A) A es ↔ ¬ DynLIS.Headline.SomeWrong A policy s answers := by
  have arr : ∀ k ≤ s, after A (es.take k) = DynLIS.applyOps A (DynLIS.Headline.played policy answers k) := by
    intro k
    induction k with
    | zero => intro _; simp [after, DynLIS.Headline.played, DynLIS.applyOps]
    | succ k ih =>
      intro hk
      have lt : k < es.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem lt, DynLIS.Headline.played, List.range_succ, List.map_append]
      unfold after DynLIS.applyOps at ih ⊢
      rw [List.foldl_append, List.foldl_append, ih (by omega)]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
        (h k _ (List.getElem?_eq_getElem lt)).1, DynLIS.Headline.played]
      rfl
  rw [correct_iff]
  constructor
  · rintro H ⟨t, lt, ne⟩
    have g := List.getElem?_eq_getElem (l := es) (i := t) (by omega)
    obtain ⟨-, a, ha, o⟩ := h t _ g
    have := H t _ g
    rw [arr _ (by omega), o, lis_eq_dyn] at this
    exact ne (ha.trans (congrArg some (Int.natCast_inj.1 this)))
  · intro H k e he
    have lt : k < s := by have := (List.getElem?_eq_some_iff.1 he).1; omega
    obtain ⟨-, a, ha, o⟩ := h k e he
    rw [arr _ (by omega), o, lis_eq_dyn]
    by_contra ne
    exact H ⟨k, lt, fun q => ne (by rw [ha, Option.some.injEq] at q; rw [q])⟩

/-- The requests of `BelowHalf`. -/
def ofReq : BelowHalf.Req → Op
  | .assign p v => .assign p (some v)
  | .ask l r => .query l r

/-- Its replies as numbers. -/
def ofReply : BelowHalf.Reply → ℕ
  | .ack => 0
  | .len k => k

theorem update_req (A : List ℤ) (q : BelowHalf.Req) : update (A.map some) (ofReq q) = (q.after A).map some := by
  cases q with
  | assign p v => exact (List.map_set ..).symm
  | ask l r => rfl

theorem answer_req (A : List ℤ) (q : BelowHalf.Req) : answer ((q.after A).map some) (ofReq q) = ofReply (q.truth A) := by
  cases q with
  | assign p v => rfl
  | ask l r => exact answer_query _ l r

/-- For `BelowHalf`: a run that looks like the ideal one is right. -/
theorem correct_of_ideal {π : BelowHalf.Policy} : ∀ (s : ℕ) (A : List ℤ) (seen : List BelowHalf.Reply) (es : List Event),
    es.map (fun e => (e.op, e.out)) = (BelowHalf.ideal π s A seen).map (fun q => (ofReq q.1, (ofReply q.2 : ℤ))) → Correct answer (A.map some) es
  | 0, A, seen, es, h => by
    have : es = [] := by simpa [BelowHalf.ideal] using h
    subst this; trivial
  | s + 1, A, seen, es, h => by
    rw [BelowHalf.ideal] at h
    split at h
    · have : es = [] := by simpa using h
      subst this; trivial
    · next q _ =>
      cases es with
      | nil => simp at h
      | cons e es =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        refine ⟨?_, ?_⟩
        · rw [h1, h2, update_req, answer_req]
        · rw [h1, update_req]; exact correct_of_ideal s _ _ es h3

/-! ### Examples: ties, empty cells, both ends included, `l > r` -/

example : answer [some 3, none, some 3, some 5, some 1] (.query 0 3) = 2 := by rw [answer_query]; decide
example : answer [some 3, none, some 3, some 5, some 1] (.query 3 3) = 1 := by rw [answer_query]; decide
example : answer [some 3, none, some 3, some 5, some 1] (.query 1 1) = 0 := by rw [answer_query]; decide
example : answer [some 3, some 4] (.query 1 0) = 0 := by rw [answer_query]; decide
example : answer [some 3, some 4] (.query 2 1) = 0 := by rw [answer_query]; decide
example : lis (update [some 3, some 3, some 5] (.assign 0 none)) = 2 := by rw [lis_eq]; decide

end RangeLIS.Final
