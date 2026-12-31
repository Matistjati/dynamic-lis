import RangeLIS.PaperText.ABridge

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1: `lem:transfer`, (eq:swap), and Appendix A of paper 1: `lem:jump`
-/

namespace RangeLIS.PaperText

/-- **`lem:transfer`, part (a)** (Section "Common preliminaries"). "Let `T` be the transfer of a word `w`.
`T(x,x) = 0`. For `x < z`, both `T(x,z) - T(x+1,z)` and `T(x,z) - T(x,z-1)` are `0` or `1`."
Difference: none. From the library: `Corridor.isTransfer_T`. -/
theorem lem_transfer_a (w : List ℕ) (hw : IsWord w) :
    (∀ x, transfer w x x = 0) ∧
    ∀ x z, x < z →
      ((transfer w x z : ℤ) - transfer w (x + 1) z = 0 ∨ (transfer w x z : ℤ) - transfer w (x + 1) z = 1) ∧
      ((transfer w x z : ℤ) - transfer w x (z - 1) = 0 ∨ (transfer w x z : ℤ) - transfer w x (z - 1) = 1) := by
  have h := Corridor.isTransfer_T w
  refine ⟨fun x => by exact_mod_cast (transfer_eq_T w x x).trans (h.diag x x le_rfl), fun x z hxz => ?_⟩
  simp only [transfer_eq_T]
  have h1 := h.left x z
  have h2 := h.right x (z - 1)
  rw [Nat.sub_add_cancel (by omega)] at h2
  omega

/-- **`lem:transfer`, part (b)**. "Let `w = w₁w₂`, with transfers `T₁` of `w₁` and `T₂` of `w₂`. Then
`T(x,z) = max_{x≤s≤z} (T₁(x,s) + T₂(s,z))`." Difference: none (`0 ≤ x ≤ z` is the domain of a transfer).
From the library: `Corridor.concatStmt`. -/
theorem lem_transfer_b (w₁ w₂ : List ℕ) (hw : IsWord (w₁ ++ w₂)) (x z : ℕ) (hxz : x ≤ z) :
    IsGreatest {v | ∃ s, x ≤ s ∧ s ≤ z ∧ transfer w₁ x s + transfer w₂ s z = v} (transfer (w₁ ++ w₂) x z) := by
  have h := Corridor.concatStmt w₁ w₂ x z hxz
  constructor
  · obtain ⟨s, h1, h2, h3⟩ := Corridor.exists_eq_opt (fun t => Corridor.T w₁ x t + Corridor.T w₂ t z) hxz
    refine ⟨s, h1, h2, ?_⟩
    have : (transfer w₁ x s : ℤ) + transfer w₂ s z = transfer (w₁ ++ w₂) x z := by
      rw [transfer_eq_T, transfer_eq_T, transfer_eq_T, h]; exact h3
    exact_mod_cast this
  · rintro v ⟨s, h1, h2, rfl⟩
    have := Corridor.T_append_ge w₁ w₂ h1 h2
    rw [← transfer_eq_T, ← transfer_eq_T, ← transfer_eq_T] at this
    exact_mod_cast this

/-- **`lem:transfer`, part (c)**. "(Monge property) `T(x,z) + T(x',z') ≥ T(x,z') + T(x',z)` for
`x ≤ x' ≤ z ≤ z'`." Difference: none. From the library: `Corridor.T_monge`. -/
theorem lem_transfer_c (w : List ℕ) (hw : IsWord w) (x x' z z' : ℕ) (h1 : x ≤ x') (h2 : x' ≤ z)
    (h3 : z ≤ z') : transfer w x z' + transfer w x' z ≤ transfer w x z + transfer w x' z' := by
  have := Corridor.T_monge w h1 h2 h3
  simp only [← transfer_eq_T] at this
  exact_mod_cast this

/-- The displayed formula in the proof of part (c): "For a single height `h`, `T(x,z) = [x<h] [h≤z]`". -/
theorem transfer_single (h x z : ℕ) :
    transfer [h] x z = (if x < h then 1 else 0) * (if h ≤ z then 1 else 0) := by
  rw [transfer_eq_rec]
  by_cases h1 : x < h <;> by_cases h2 : h ≤ z <;> simp [transferRec, h1, h2]

/-- "For a single height … `T(x,z) + T(x',z') - T(x,z') - T(x',z) = ([x<h]-[x'<h]) ([h≤z]-[h≤z'])`. So the
expression is `0`", for `x ≤ x' ≤ z ≤ z'`. -/
theorem transfer_single_monge (h x x' z z' : ℕ) (h1 : x ≤ x') (h2 : x' ≤ z) (h3 : z ≤ z') :
    transfer [h] x z + transfer [h] x' z' = transfer [h] x z' + transfer [h] x' z := by
  simp only [transfer_single]
  split_ifs <;> omega

/-- **(eq:swap)**. The two other forms of the Monge property, "for `x ≤ x' ≤ z ≤ z'`". -/
theorem eq_swap (w : List ℕ) (hw : IsWord w) (x x' z z' : ℕ) (h1 : x ≤ x') (h2 : x' ≤ z) (h3 : z ≤ z') :
    (transfer w x z' : ℤ) - transfer w x z ≤ (transfer w x' z' : ℤ) - transfer w x' z ∧
    (transfer w x z' : ℤ) - transfer w x' z' ≤ (transfer w x z : ℤ) - transfer w x' z := by
  have := lem_transfer_c w hw x x' z z' h1 h2 h3
  omega

/-- **`lem:jump`** (Appendix "Two selectors"). "Let `T` be the transfer of a word `w`. For every
`j ∈ {1,…,n}` there is a number `θ_j ∈ {0,…,j}` such that `T(x,j) - T(x,j-1) = [θ_j ≤ x]` for all `x < j`."
Difference: none (`n` is a bound for the heights, as in Section "The index of a snapshot"; it is not needed).
From the library: `Corridor.IsTransfer.jump`. -/
theorem lem_jump (w : List ℕ) (hw : IsWord w) (n : ℕ) (hn : ∀ h ∈ w, h ≤ n) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ n) :
    ∃ θ ≤ j, ∀ x < j, (transfer w x j : ℤ) - transfer w x (j - 1) = if θ ≤ x then 1 else 0 := by
  obtain ⟨θ, h3, h4⟩ := (Corridor.isTransfer_T w).jump h1
  refine ⟨θ, h3, fun x hx => ?_⟩
  rw [transfer_eq_T, transfer_eq_T, h4 x]
  simp [hx]

/-! ### Examples -/

/-- A word, and values of its transfer (the array `5, 2, 5, empty, 3` of the text has the word `2 5 3 1`). -/
example : IsWord [2, 5, 3, 1] := ⟨by decide, by decide⟩
example : transfer [2, 5, 3, 1] 0 5 = 2 := by rw [transfer_eq_rec]; decide
example : transfer [2, 5, 3, 1] 2 4 = 1 := by rw [transfer_eq_rec]; decide

end RangeLIS.PaperText
