import RangeLIS.PaperText.YGapBatch

/-!
# A run of operations is a run of single assignments

`sim`: the run `runO` of the operations of `adv` is the run `runL` of the old program with the adversary `advB`, looked at only when an operation is finished. `num` is the number of assignments to the new array until then. So if all lengths of the old
program are right, all reports are right; and an operation with `k` assignments takes the time of these and at most `5k` steps more.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.Gap

open RangeLIS.PaperText Steps

variable {σ : Type} {U : ℕ} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {T0 : σ}

/-- The number of assignments to the new array in the first `i` operations, if the reports are `R`. -/
def num (U : ℕ) (adv : List ℕ → List (ℕ × Option ℤ)) (R : List ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, (inner U (adv (R.take j))).length

/-- The time of the assignment number `j` (from 0) of the old program. -/
def tm (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (T0 : σ) (av : List ℕ → ℕ × ℤ) (j : ℕ) : ℕ := (B (av (runL B T0 av j).val.2) (runL B T0 av j).val.1).cost

/-! ## The old program -/

theorem runL_length (av : List ℕ → ℕ × ℤ) : ∀ i, (runL B T0 av i).val.2.length = i
  | 0 => rfl
  | i+1 => by simp only [runL, val_bind, val_pure, List.length_append, List.length_singleton, runL_length av i]

theorem runL_take (av : List ℕ → ℕ × ℤ) {i : ℕ} : ∀ t, i ≤ t → (runL B T0 av t).val.2.take i = (runL B T0 av i).val.2 := by
  refine Nat.le_induction ?_ fun t h ih => ?_
  · exact List.take_of_length_le (runL_length av i).le
  · rw [runL]; simp only [val_bind, val_pure]
    rw [List.take_append_of_le_length (by rw [runL_length]; exact h), ih]

theorem runL_cost (av : List ℕ → ℕ × ℤ) : ∀ i, (runL B T0 av i).cost = ∑ j ∈ range i, tm B T0 av j
  | 0 => rfl
  | i+1 => by
    rw [sum_range_succ, ← runL_cost av i, runL]
    simp only [cost_bind, cost_pure, add_zero]; rfl

/-! ## One operation -/

/-- `seqS` does what the old program does, if its adversary chooses the assignments `as`. -/
theorem seqS_spec (av : List ℕ → ℕ × ℤ) : ∀ (as : List (ℕ × ℤ)) (N l : ℕ), (∀ (u : List ℕ) (h : u.length < as.length), av ((runL B T0 av N).val.2 ++ u) = as[u.length]) →
    ∃ s : List ℕ, s.length = as.length ∧ (runL B T0 av (N + as.length)).val = ((seqS B as (runL B T0 av N).val.1 l).val.1, (runL B T0 av N).val.2 ++ s) ∧
      (seqS B as (runL B T0 av N).val.1 l).val.2 = s.getLastD l ∧
      (seqS B as (runL B T0 av N).val.1 l).cost + ∑ j ∈ range N, tm B T0 av j = as.length + 1 + ∑ j ∈ range (N + as.length), tm B T0 av j
  | [], N, l, _ => ⟨[], rfl, by simp [seqS], rfl, by simp [seqS]⟩
  | a :: as, N, l, h => by
    have h0 : av (runL B T0 av N).val.2 = a := by have := h [] (by simp); rwa [List.append_nil] at this
    have e : (runL B T0 av (N+1)).val = ((B a (runL B T0 av N).val.1).val.1, (runL B T0 av N).val.2 ++ [(B a (runL B T0 av N).val.1).val.2]) := by
      rw [runL]; simp only [val_bind, val_pure, h0]
    obtain ⟨s, s1, s2, s3, s4⟩ := seqS_spec av as (N+1) (B a (runL B T0 av N).val.1).val.2 fun u hu => by
      have := h ((B a (runL B T0 av N).val.1).val.2 :: u) (by simpa using hu)
      rw [e, List.append_assoc]; exact this
    rw [e] at s2 s3 s4
    dsimp only at s2 s3 s4
    have en : N + (a :: as).length = N + 1 + as.length := by rw [List.length_cons]; omega
    refine ⟨(B a (runL B T0 av N).val.1).val.2 :: s, by rw [List.length_cons, List.length_cons, s1], ?_, ?_, ?_⟩
    · rw [en, s2, seqS]; simp only [val_bind, List.append_assoc, List.singleton_append]
    · rw [seqS]; simp only [val_bind]; rw [s3, List.getLastD_cons]
    · rw [en, seqS]; simp only [cost_bind, cost_tick, List.length_cons]
      have : tm B T0 av N = (B a (runL B T0 av N).val.1).cost := by rw [tm, h0]
      rw [sum_range_succ, this] at s4
      omega

/-- The array of the old program after the assignments `as`. -/
theorem arrAt_seq (A : Arr) (av : List ℕ → ℕ × ℤ) (rr : List ℕ) (N : ℕ) (as : List (ℕ × ℤ)) : ∀ k (hk : k ≤ as.length), (∀ j (h : j < as.length), av (rr.take (N + j)) = as[j]) →
    arrAt A av rr (N + k) = (as.take k).foldl (fun (A : Arr) (a : ℕ × ℤ) => Function.update A a.1 (some a.2)) (arrAt A av rr N)
  | 0, _, _ => rfl
  | k+1, hk, h => by
    rw [← Nat.add_assoc, arrAt, arrAt_seq A av rr N as k (by omega) h, h k (by omega), List.take_succ_eq_append_getElem (by omega), List.foldl_append]; rfl

theorem num_congr {adv : List ℕ → List (ℕ × Option ℤ)} {R R' : List ℕ} {i : ℕ} (h : R.take i = R'.take i) : num U adv R i = num U adv R' i := by
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have := congrArg (List.take j) h
  rw [List.take_take, List.take_take, min_eq_left hj.le] at this
  rw [this]

variable {adv : List ℕ → List (ℕ × Option ℤ)}

/-- The state after `i` operations: `N` assignments of the old program were done, and an operation begins. -/
structure At (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (T0 : σ) (U : ℕ) (adv : List ℕ → List (ℕ × Option ℤ)) (i : ℕ) : Prop where
  len : (runO U B T0 adv i).val.2.length = i
  st : (runL B T0 (advB U adv) (num U adv (runO U B T0 adv i).val.2 i)).val.1 = (runO U B T0 adv i).val.1
  nx : ∀ u, advB U adv ((runL B T0 (advB U adv) (num U adv (runO U B T0 adv i).val.2 i)).val.2 ++ u) = next U adv (u.length + 1) (runO U B T0 adv i).val.2 u

/-- **One operation.** -/
theorem opS_spec {i : ℕ} (h : At B T0 U adv i) : let R := (runO U B T0 adv i).val.2; let N := num U adv R i; let as := inner U (adv R)
    ∃ s : List ℕ, s.length = as.length ∧ (runL B T0 (advB U adv) (N + as.length)).val = ((opS U B (adv R) (runO U B T0 adv i).val.1).val.1, (runL B T0 (advB U adv) N).val.2 ++ s) ∧
      (opS U B (adv R) (runO U B T0 adv i).val.1).val.2 = s.getLastD 0 - 1 ∧
      (opS U B (adv R) (runO U B T0 adv i).val.1).cost + ∑ j ∈ range N, tm B T0 (advB U adv) j ≤ 5 * as.length + ∑ j ∈ range (N + as.length), tm B T0 (advB U adv) j := by
  intro R N as
  obtain ⟨s, s1, s2, s3, s4⟩ := seqS_spec (B := B) (T0 := T0) (advB U adv) as N 0 fun u hu => by rw [h.nx u]; exact next_in hu _
  have h1 := (inner_pos (U := U) (adv R)).1
  obtain ⟨i1, i2⟩ := innerS_spec (U := U) (adv R)
  have i3 : (innerS U (adv R)).cost ≤ as.length + 1 := by
    change (innerS U (adv R)).cost ≤ (inner U (adv R)).length + 1
    cases adv R with
    | nil => exact Nat.le_succ 1
    | cons a ms => exact (List.length_map (as := a :: ms) (move U)).symm ▸ le_rfl
  rw [h.st] at s2 s3 s4
  refine ⟨s, s1, ?_, ?_, ?_⟩
  · rw [s2, opS]; simp only [val_bind, val_pure, i1]; rfl
  · rw [opS]; simp only [val_bind, val_pure, i1]; rw [← s3]
  · have i1' : (innerS U (adv R)).val = as := i1
    have h1' : 1 ≤ as.length := h1
    rw [opS]; simp only [cost_bind, cost_pure, cost_tick, i1']
    omega

theorem runO_succ (i : ℕ) : (runO U B T0 adv (i+1)).val = ((opS U B (adv (runO U B T0 adv i).val.2) (runO U B T0 adv i).val.1).val.1,
    (runO U B T0 adv i).val.2 ++ [(opS U B (adv (runO U B T0 adv i).val.2) (runO U B T0 adv i).val.1).val.2]) ∧
    (runO U B T0 adv (i+1)).cost = (runO U B T0 adv i).cost + (opS U B (adv (runO U B T0 adv i).val.2) (runO U B T0 adv i).val.1).cost := by
  rw [runO]; exact ⟨rfl, rfl⟩

theorem num_succ {i : ℕ} (h : At B T0 U adv i) : num U adv (runO U B T0 adv (i+1)).val.2 (i+1) = num U adv (runO U B T0 adv i).val.2 i + (inner U (adv (runO U B T0 adv i).val.2)).length := by
  have e : (runO U B T0 adv (i+1)).val.2.take i = (runO U B T0 adv i).val.2 := by
    rw [(runO_succ i).1, List.take_append_of_le_length h.len.ge, List.take_of_length_le h.len.le]
  rw [num, sum_range_succ, e]
  congr 1
  exact num_congr (by rw [e, List.take_of_length_le h.len.le])

/-- **The runs agree** after each operation. -/
theorem sim : ∀ i, At B T0 U adv i
  | 0 => ⟨rfl, rfl, fun u => rfl⟩
  | i+1 => by
    have h := sim i
    obtain ⟨s, s1, s2, s3, -⟩ := opS_spec h
    have e := (runO_succ (U := U) (B := B) (T0 := T0) (adv := adv) i).1
    refine ⟨by rw [e, List.length_append, h.len]; rfl, ?_, fun u => ?_⟩
    · rw [num_succ h, s2, e]
    · rw [num_succ h, s2, e, List.append_assoc, h.nx, next_skip s1, s3]

/-! ## The whole run -/

/-- **The reports**, if the first `t` lengths of the old program are right, and the operations need at most `t` assignments. -/
theorem reports_ops {n t : ℕ} {A : Arr} (hA : Small n U A) (hadv : IsAdvB n U adv)
    (h : ∀ m < t, (runL B T0 (advB U adv) t).val.2[m]? = some (lisArr (n+1) (arrAt (front U A) (advB U adv) (runL B T0 (advB U adv) t).val.2 (m+1)))) :
    ∀ i, num U adv (runO U B T0 adv i).val.2 i ≤ t →
      arrAt (front U A) (advB U adv) (runL B T0 (advB U adv) t).val.2 (num U adv (runO U B T0 adv i).val.2 i) = front U (arrAtB A adv (runO U B T0 adv i).val.2 i) ∧
      ∀ j < i, (runO U B T0 adv i).val.2[j]? = some (lisArr n (arrAtB A adv (runO U B T0 adv i).val.2 (j+1)))
  | 0, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | i+1, ht => by
    have hs := sim (B := B) (T0 := T0) (U := U) (adv := adv) i
    obtain ⟨s, s1, s2, s3, -⟩ := opS_spec hs
    rw [num_succ hs] at ht ⊢
    obtain ⟨g1, g2⟩ := reports_ops hA hadv h i (by omega)
    set R := (runO U B T0 adv i).val.2 with hR
    set N := num U adv R i
    set as := inner U (adv R)
    set rr := (runL B T0 (advB U adv) t).val.2 with hrr
    have h1 : 1 ≤ as.length := (inner_pos (U := U) (adv R)).1
    have e := congrArg Prod.snd (runO_succ (U := U) (B := B) (T0 := T0) (adv := adv) i).1
    rw [← hR] at e
    set x := (opS U B (adv R) (runO U B T0 adv i).val.1).val.2
    have e' : (runO U B T0 adv (i+1)).val.2 = R ++ [x] := e
    have hl : R.length = i := hs.len
    have k1 : ∀ m ≤ N + as.length, rr.take m = (runL B T0 (advB U adv) m).val.2 := fun m hm => runL_take _ t (hm.trans ht)
    have new : arrAt (front U A) (advB U adv) rr (N + as.length) = front U (arrAtB A adv (R ++ [x]) (i+1)) := by
      rw [arrAt_seq _ _ _ _ as as.length le_rfl fun j hj => ?_, List.take_length, g1, front_inner (hadv R).2, arrAtB, List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le]
      · congr 1; congr 1
        exact arrAtB_congr i (by rw [List.take_append_of_le_length hl.ge])
      · have hu : rr.take (N + j) = (runL B T0 (advB U adv) N).val.2 ++ s.take j := by
          have : rr.take (N + j) = (rr.take (N + as.length)).take (N + j) := by rw [List.take_take, min_eq_left (by omega)]
          rw [this, k1 _ le_rfl, s2, List.take_append, runL_length, Nat.add_sub_cancel_left, List.take_of_length_le (by rw [runL_length]; omega)]
        have hsj : (s.take j).length = j := by rw [List.length_take, s1]; exact min_eq_left hj.le
        rw [hu, hs.nx, next_in (by rw [hsj]; exact hj)]
        simp only [hsj]; rfl
    refine ⟨by rw [e']; exact new, fun j hj => ?_⟩
    rw [e']
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · rw [List.getElem?_append_left (by omega), g2 j hj']
      congr 2
      exact arrAtB_congr (j+1) (by rw [List.take_append_of_le_length (by omega)])
    · rw [List.getElem?_append_right hl.le, hl, Nat.sub_self]
      have last : rr[N + as.length - 1]? = some (s.getLastD 0) := by
        have : rr[N + as.length - 1]? = (rr.take (N + as.length))[N + as.length - 1]? := by rw [List.getElem?_take_of_lt (by omega)]
        rw [this, k1 _ le_rfl, s2, List.getElem?_append_right (by rw [runL_length]; omega), runL_length, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, s1,
          show N + as.length - 1 - N = as.length - 1 by omega, List.getElem?_eq_getElem (by omega)]; rfl
      have := h (N + as.length - 1) (by omega)
      rw [last, show N + as.length - 1 + 1 = N + as.length by omega, new, lis_front (arrAtB_small hA hadv _ _)] at this
      have hx : x = s.getLastD 0 - 1 := s3
      have hx' : x = lisArr n (arrAtB A adv (R ++ [x]) (j+1)) := by have := Option.some.inj this; omega
      exact congrArg some hx'

/-- **The time of one operation**, if each assignment of the old program takes at most `X` steps. -/
theorem opS_cost {i X : ℕ} (h : ∀ j < num U adv (runO U B T0 adv i).val.2 i + (inner U (adv (runO U B T0 adv i).val.2)).length, tm B T0 (advB U adv) j ≤ X) :
    (opS U B (adv (runO U B T0 adv i).val.2) (runO U B T0 adv i).val.1).cost ≤ (inner U (adv (runO U B T0 adv i).val.2)).length * (X + 5) := by
  obtain ⟨-, -, -, -, s4⟩ := opS_spec (sim (B := B) (T0 := T0) (U := U) (adv := adv) i)
  rw [sum_range_add] at s4
  have : ∑ x ∈ range (inner U (adv (runO U B T0 adv i).val.2)).length, tm B T0 (advB U adv) (num U adv (runO U B T0 adv i).val.2 i + x) ≤ (inner U (adv (runO U B T0 adv i).val.2)).length * X := by
    have := sum_le_card_nsmul (range (inner U (adv (runO U B T0 adv i).val.2)).length) (fun x => tm B T0 (advB U adv) (num U adv (runO U B T0 adv i).val.2 i + x)) X
      fun x hx => h _ (Nat.add_lt_add_left (mem_range.1 hx) _)
    rwa [card_range, smul_eq_mul] at this
  rw [Nat.mul_add]; omega

/-- **The time** of the first `i` operations. -/
theorem runO_cost : ∀ i, (runO U B T0 adv i).cost ≤ 5 * num U adv (runO U B T0 adv i).val.2 i + ∑ j ∈ range (num U adv (runO U B T0 adv i).val.2 i), tm B T0 (advB U adv) j
  | 0 => Nat.zero_le _
  | i+1 => by
    have hs := sim (B := B) (T0 := T0) (U := U) (adv := adv) i
    obtain ⟨-, -, -, -, s4⟩ := opS_spec hs
    have := runO_cost i
    rw [num_succ hs, (runO_succ i).2]
    omega

end RangeLIS.PaperText.Cube.Gap
