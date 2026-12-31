module

public import RangeLIS.LowerRand.Prob

/-!
# One copy with a budget, and the majority vote

A part of a larger file of the development: only what the theorems and tests of this project use, `count_add_count_le`,
`majority_eq`, `count_map_finRange`.
-/

@[expose] public section

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

variable (D : RRLStruct) (B : ℕ)

/-! ### Majority -/

theorem count_add_count_le {α : Type} [BEq α] [LawfulBEq α] {a b : α} (hab : a ≠ b) :
    ∀ xs : List α, xs.count a + xs.count b ≤ xs.length
  | [] => by simp
  | x :: xs => by
    have := count_add_count_le hab xs
    by_cases ha : x = a
    · subst ha; simp [hab]; omega
    · by_cases hb : x = b
      · subst hb; simp [ha]; omega
      · simp [ha, hb]; omega

/-- A value returned by more than half of the copies is the majority. -/
theorem majority_eq (xs : List (Option ℕ)) (x : ℕ) (hx : xs.length < 2 * xs.count (some x)) :
    majority xs = x := by
  unfold majority
  have hmem : x ∈ xs.filterMap id := by
    rw [List.mem_filterMap]
    exact ⟨some x, List.count_pos_iff.1 (by omega), rfl⟩
  cases hf : (xs.filterMap id).find? (fun y => decide (xs.length < 2 * xs.count (some y))) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hx) (hf x hmem)
  | some y =>
    have hy := List.find?_some hf
    simp only [decide_eq_true_eq] at hy
    simp only [Option.getD_some]
    by_contra hne
    have := count_add_count_le (a := some y) (b := some x) (by simpa using hne) xs
    omega

theorem count_map_finRange {α : Type} [BEq α] [LawfulBEq α] {k : ℕ} (f : Fin k → α) (a : α)
    [DecidablePred (fun i => f i = a)] :
    ((List.finRange k).map f).count a = (univ.filter (fun i => f i = a)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.count_cons]
    have := ih (fun i => f i.succ)
    rw [Function.comp_def, this, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : f 0 = a <;> simp [h, add_comm]

end RangeLIS.Lower.Rand
