module

public import RangeLIS.SqrtIndelWave

/-!
# Insertions and deletions, counted: the edit, splits and merges, the queries

A part of a larger file of the development: only what the theorems and tests of this project use, `insL_spec`,
`delL_spec`.
-/

@[expose] public section

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg DynLIS

/-! ### Changing the values of a block -/

theorem insL_spec (y : ℤ) : ∀ (i : ℕ) (l : List ℤ),
    (insL y i l).val = l.take i ++ y :: l.drop i ∧ (insL y i l).cost ≤ l.length + 1
  | i, [] => by simp [insL]
  | 0, z :: l => by simp [insL]
  | i + 1, z :: l => by
    obtain ⟨h1, h2⟩ := insL_spec y i l
    simp only [insL, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, List.length_cons]
    exact ⟨rfl, by omega⟩

theorem delL_spec : ∀ (i : ℕ) (l : List ℤ), i < l.length →
    ∃ z, (delL i l).val = (some z, l.take i ++ l.drop (i + 1)) ∧ l = l.take i ++ z :: l.drop (i + 1) ∧
      (delL i l).cost ≤ l.length + 1
  | _, [], h => by simp at h
  | 0, z :: l, _ => ⟨z, rfl, rfl, by simp [delL]⟩
  | i + 1, z :: l, h => by
    obtain ⟨w, h1, h2, h3⟩ := delL_spec i l (by simpa using h)
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [delL, val_bind, val_pure, h1]; rfl
    · rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ← h2]
    · simp only [delL, cost_bind, cost_tick, cost_pure, List.length_cons]; omega

end RangeLIS.SqrtIndel
