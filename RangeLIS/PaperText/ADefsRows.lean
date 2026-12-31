import RangeLIS.PaperText.ADefs

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The paragraph "Winners" of Section 2 of paper 1: rows, columns, scores, weights, best rows

* `Crossing F σ`       condition (eq:crossing) for the feasible pairs `F` and the scores `σ`
* `IsBest F σ ω j i`   row `i` is a best row at the column `j`, for the weights `ω`
* `maxAt F σ ω j`      `g(j)`, the maximum of `ω(i) + σ(i, j)` over the rows that are feasible at `j`
* `bump a b ω`         the weights after "the weights of the rows in the interval `[a, b]` increase by 1"
-/

namespace RangeLIS.PaperText

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- Condition (eq:crossing). "For rows `i < i'` and columns `j < j'` we demand: if `(i, j')` and `(i', j)`
are feasible, then so are `(i, j)` and `(i', j')`, and then
`σ(i, j) + σ(i', j') ≥ σ(i, j') + σ(i', j)`." -/
structure Crossing (F : ι → κ → Prop) (σ : ι → κ → ℤ) : Prop where
  /-- feasibility of the other two pairs -/
  feas : ∀ i i' j j', i < i' → j < j' → F i j' → F i' j → F i j ∧ F i' j'
  /-- the inequality -/
  ineq : ∀ i i' j j', i < i' → j < j' → F i j' → F i' j → σ i j' + σ i' j ≤ σ i j + σ i' j'

/-- "a row where the maximum is attained is a *best row* at `j`" (among the feasible rows). -/
def IsBest (F : ι → κ → Prop) (σ : ι → κ → ℤ) (ω : ι → ℤ) (j : κ) (i : ι) : Prop :=
  F i j ∧ ∀ i', F i' j → ω i' + σ i' j ≤ ω i + σ i j

/-- `g(j) = max_i (ω(i) + σ(i, j))` "over the feasible rows". It is a maximum if there is a feasible row
(`maxAt_isGreatest`), and only then it is used. -/
noncomputable def maxAt (F : ι → κ → Prop) (σ : ι → κ → ℤ) (ω : ι → ℤ) (j : κ) : ℤ :=
  sSup {v | ∃ i, F i j ∧ ω i + σ i j = v}

/-- "the weights of the rows in an interval `I` increase by `1`", with `I = [a, b]`. -/
def bump (a b : ι) (ω : ι → ℤ) (i : ι) : ℤ := ω i + if a ≤ i ∧ i ≤ b then 1 else 0

variable {F : ι → κ → Prop} {σ : ι → κ → ℤ} {ω : ι → ℤ} {j : κ}

/-- If there is a feasible row, then there is a best row. -/
theorem exists_isBest [Finite ι] (h : ∃ i, F i j) : ∃ i, IsBest F σ ω j i := by
  obtain ⟨i, hi, hm⟩ := Set.exists_max_image {i | F i j} (fun i => ω i + σ i j) (Set.toFinite _) h
  exact ⟨i, hi, fun i' hi' => hm i' hi'⟩

theorem IsBest.isGreatest {i : ι} (h : IsBest F σ ω j i) :
    IsGreatest {v | ∃ i, F i j ∧ ω i + σ i j = v} (ω i + σ i j) :=
  ⟨⟨i, h.1, rfl⟩, by rintro v ⟨i', hi', rfl⟩; exact h.2 i' hi'⟩

theorem IsBest.maxAt_eq {i : ι} (h : IsBest F σ ω j i) : maxAt F σ ω j = ω i + σ i j :=
  h.isGreatest.csSup_eq

/-- `maxAt` is the maximum over the feasible rows. -/
theorem maxAt_isGreatest [Finite ι] (h : ∃ i, F i j) :
    IsGreatest {v | ∃ i, F i j ∧ ω i + σ i j = v} (maxAt F σ ω j) := by
  obtain ⟨i, hi⟩ := exists_isBest (σ := σ) (ω := ω) h
  exact hi.maxAt_eq ▸ hi.isGreatest

/-- There is a least best row. -/
theorem exists_least_best [Finite ι] (h : ∃ i, F i j) : ∃ i, IsLeast {i | IsBest F σ ω j i} i := by
  obtain ⟨i, hi, hm⟩ := Set.exists_min_image {i | IsBest F σ ω j i} id (Set.toFinite _) (exists_isBest h)
  exact ⟨i, hi, fun i' hi' => hm i' hi'⟩

/-- There is a greatest best row. -/
theorem exists_greatest_best [Finite ι] (h : ∃ i, F i j) :
    ∃ i, IsGreatest {i | IsBest F σ ω j i} i := by
  obtain ⟨i, hi, hm⟩ := Set.exists_max_image {i | IsBest F σ ω j i} id (Set.toFinite _) (exists_isBest h)
  exact ⟨i, hi, fun i' hi' => hm i' hi'⟩

end RangeLIS.PaperText
