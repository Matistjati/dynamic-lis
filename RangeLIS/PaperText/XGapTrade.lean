import RangeLIS.PaperText.XGapSpec
import RangeLIS.PaperText.XGapMain

/-!
# The theorem of paper 2 on requests that are fixed in advance

The words of paper 2 (`E.play`: positions from 1, arrays as functions, an adversary) for the fixed requests of `XGapDefs.lean` (`playOn`: positions from 0, arrays as lists): `advOf qs` is the adversary that makes the requests `qs`.  `play_advOf`: the two runs are the same.  `fixed_of_bounds`, `mem_of_bounds`: from `Bounds` of `QSpec.lean` to `Fixed` and to the memory.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes numBits)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (Stored Bounds)

/-- An operation of paper 2 with positions from 0. -/
def ofE : E.Op → Op (ℕ × ℤ)
  | .assign h y => .edit (h - 1, y)
  | .report l r => .ask (l - 1) (r - 1)

def ofDone (N : ℕ) (e : E.Done) : Done (List ℤ) (ℕ × ℤ) := ⟨ofE e.op, E.arr N e.arr, e.ans, e.steps⟩

theorem ofE_toE (q : Op (ℕ × ℤ)) : ofE (toE q) = q := by cases q <;> rfl

theorem toE_in {N : ℕ} {q : Op (ℕ × ℤ)} (h : IntsOk N q) : (toE q).In N := by
  cases q with
  | edit e => simp only [IntsOk] at h; simp only [toE, E.Op.In]; omega
  | ask l r => simp only [IntsOk] at h; simp only [toE, E.Op.In]; omega

theorem advOf_in {N : ℕ} (hN : 1 ≤ N) {qs : List (Op (ℕ × ℤ))} (h : ∀ q ∈ qs, IntsOk N q) (seen : List (Option ℕ)) : (advOf qs seen).In N := by
  refine toE_in ?_
  rcases Nat.lt_or_ge seen.length qs.length with c | c
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · rw [List.getD_eq_default _ _ c]; exact ⟨le_rfl, hN⟩

/-- The array of paper 2 for a list. -/
theorem arr_of (A : List ℤ) : E.arr A.length (fun i => A.getD (i - 1) 0) = A := by
  refine List.ext_getElem E.length_arr fun i i1 i2 => ?_
  simp [E.arr, i2]

/-- **The two runs are the same.** -/
theorem play_advOf (S : Service (List Bool)) (N : ℕ) (all : List (Op (ℕ × ℤ))) : ∀ (qs : List (Op (ℕ × ℤ))) (σ : S.State) (A : ℕ → ℤ) (seen : List (Option ℕ)),
    all.drop seen.length = qs → playOn (ofService S) intsW σ (E.arr N A) qs = (E.play S (advOf all) qs.length σ A seen).map (ofDone N) ∧
      ((E.play S (advOf all) qs.length σ A seen).map fun e => ofE e.op) = qs
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | q :: qs, σ, A, seen, h => by
    have lt : seen.length < all.length := by
      by_contra c
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt c)] at h; cases h
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at h
    have hq : advOf all seen = toE q := by rw [advOf, List.getD_eq_getElem _ _ lt, h.1]
    cases q with
    | edit e =>
      have hq' : advOf all seen = .assign (e.1 + 1) e.2 := hq
      have ih := play_advOf S N all qs (S.assign σ e.1 e.2).val (Function.update A (e.1 + 1) e.2) (none :: seen) h.2
      rw [E.arr_update (Nat.succ_pos _)] at ih
      rw [List.length_cons, E.play]
      simp only [hq', Nat.add_sub_cancel, List.map_cons]
      exact ⟨congrArg₂ List.cons rfl ih.1, congrArg₂ List.cons rfl ih.2⟩
    | ask l r =>
      have hq' : advOf all seen = .report (l + 1) (r + 1) := hq
      have ih := play_advOf S N all qs σ A (some (S.ask σ l r).val :: seen) h.2
      rw [List.length_cons, E.play]
      simp only [hq', Nat.add_sub_cancel, List.map_cons]
      exact ⟨congrArg₂ List.cons rfl ih.1, congrArg₂ List.cons rfl ih.2⟩

theorem right_of (N : ℕ) {L : List E.Done} (h : E.AllRight L) (hin : ∀ e ∈ L, e.op.In N) : AllRight intsW (L.map (ofDone N)) := by
  intro d hd l r hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  have h1 := h e he
  have h2 := hin e he
  cases k : e.op with
  | assign p y => rw [ofDone, k] at hl; cases hl
  | report i j =>
    rw [k] at h2
    obtain ⟨i1, i2, i3⟩ := h2
    have e1 : ofE e.op = .ask l r := hl
    rw [k] at e1
    cases e1
    exact (h1 i j k).trans (congrArg some (E.rangeLis_eq e.arr i1 i2 i3).symm)

theorem times_of (N : ℕ) : ∀ L : List E.Done, editTimes (L.map (ofDone N)) = E.assignTimes L
  | [] => rfl
  | ⟨.assign p y, A, x, s⟩ :: L => congrArg (List.cons s) (times_of N L)
  | ⟨.report l r, A, x, s⟩ :: L => times_of N L

theorem play_in (S : Service (List Bool)) {N : ℕ} {adv : E.Adversary} (h : ∀ seen, (adv seen).In N) : ∀ (t : ℕ) (σ : S.State) (A : ℕ → ℤ) (seen : List (Option ℕ)), ∀ e ∈ E.play S adv t σ A seen, e.op.In N
  | 0, _, _, _, e, he => by cases he
  | t + 1, σ, A, seen, e, he => by
    have hs := h seen
    rw [E.play] at he
    generalize adv seen = q at hs he
    cases q with
    | assign p y =>
      rcases List.mem_cons.1 he with rfl | he
      · exact hs
      · exact play_in S h t _ _ _ e he
    | report l r =>
      rcases List.mem_cons.1 he with rfl | he
      · exact hs
      · exact play_in S h t _ _ _ e he

variable {S : Service (List Bool)} {St : Stored} {B D U W : ℝ} {C a N : ℕ}

/-- **The theorem of paper 2 on fixed requests.** -/
theorem fixed_of_bounds (hN : 1 ≤ N) (h : Bounds S St B D C a N U W) {T : ℕ} (hT : (T : ℝ) ≤ (N : ℝ) ^ B) :
    Fixed (ofService S) intsW (fun A => A.length = N) (IntsOk N) (tapes (numBits a a N)) T ((N : ℝ) ^ (-B)) (D * N * Real.logb 2 N ^ C) (D * U * Real.logb 2 N ^ C) (D * W * Real.logb 2 N ^ C) := by
  have run := fun (w : List Bool) (A : List ℤ) (hA : A.length = N) (qs : List (Op (ℕ × ℤ))) =>
    (play_advOf S N qs qs (S.start w A).val (fun i => A.getD (i - 1) 0) [] rfl).1
  have same : ∀ A : List ℤ, A.length = N → E.arr N (fun i => A.getD (i - 1) 0) = A := fun A hA => by rw [← hA]; exact arr_of A
  refine ⟨fun A hA qs hq hl => ?_, fun w hw A hA => ?_, fun w hw A hA qs hq => ?_, fun w hw A hA qs hq => ?_⟩
  · obtain ⟨h1, -⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
    rw [same A hA] at h1
    refine (h1 qs.length ((Nat.cast_le.2 hl).trans hT)).trans (prob_up _ fun w hr => ?_)
    have := run w A hA qs
    rw [same A hA] at this
    change AllRight intsW (playOn (ofService S) intsW (S.start w A).val A qs)
    rw [this]
    exact right_of N hr (play_in S (advOf_in hN hq) _ _ _ _)
  · obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf []) (advOf_in hN fun q hq => by cases hq)
    rw [same A hA] at h1
    exact (h1 w hw).1
  · obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
    rw [same A hA] at h1
    have := run w A hA qs
    rw [same A hA] at this
    change ((editTimes (playOn (ofService S) intsW (S.start w A).val A qs)).sum : ℝ) ≤ (editTimes (playOn (ofService S) intsW (S.start w A).val A qs)).length * _
    rw [this, times_of]
    have h2 := ((h1 w hw).2 qs.length).2.2 (E.assignTimes (E.play S (advOf qs) qs.length (S.start w A).val (fun i => A.getD (i - 1) 0) [])).length
    rwa [List.take_length] at h2
  · obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
    rw [same A hA] at h1
    have := run w A hA qs
    rw [same A hA] at this
    change AsksLe (playOn (ofService S) intsW (S.start w A).val A qs) _
    rw [this]
    intro d hd l r hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    cases k : e.op with
    | assign p y => rw [ofDone, k] at hl; cases hl
    | report i j => exact ((h1 w hw).2 qs.length).2.1 e he i j k

/-- **Its memory.** -/
theorem mem_of_bounds (hN : 1 ≤ N) (h : Bounds S St B D C a N U W) {w : List Bool} (hw : w ∈ tapes (numBits a a N)) {A : List ℤ} (hA : A.length = N) {qs : List (Op (ℕ × ℤ))} (hq : ∀ q ∈ qs, IntsOk N q) :
    ∃ M : ℕ, (M : ℝ) ≤ D * N * Real.logb 2 N ^ C ∧ memS St w A qs M := by
  obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
  rw [show E.arr N (fun i => A.getD (i - 1) 0) = A by rw [← hA]; exact arr_of A] at h1
  exact ((h1 w hw).2 qs.length).1

end RangeLIS.PaperText.XGap
