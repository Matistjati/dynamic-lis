import RangeLIS.PaperText.AEdits

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 13 of paper 1: `lem:count`

`Edits d w₀ w` says that `d` edits lead from the word `w₀` of the snapshot to the present word `w`, through words. The two words are
those of a node, or the concatenations for some consecutive siblings; the lemma needs only the edits.
-/

namespace RangeLIS.PaperText

variable {d : ℕ} {w₀ w : List ℕ}

/-- **`lem:count`, part (a)** (Section "Boxes and the counting lemma"). "Let `Δ = C - C⁰` for a node, or for the concatenation of
some consecutive siblings, with `d` edits. Let `(x¹,z¹), (x²,z²), …` be feasible pairs with `x¹ ≤ x² ≤ ⋯` and `z¹ ≤ z² ≤ ⋯`. Then
`Δ(xⁱ,zⁱ) ≠ Δ(xⁱ⁺¹,zⁱ⁺¹)` for at most `2d` indices `i`." The pairs have the numbers `0, …, N`, for any `N`; so the bound holds for
infinite sequences, too. Difference: none. From the library: `Corridor.runsStmt`. -/
theorem lem_count_a (he : Edits d w₀ w) (N : ℕ) (x z : ℕ → ℕ) (hf : ∀ i ≤ N, x i ≤ z i)
    (hx : ∀ i < N, x i ≤ x (i + 1)) (hz : ∀ i < N, z i ≤ z (i + 1)) :
    ((Finset.range N).filter fun i => (transfer w (x i) (z i) : ℤ) - transfer w₀ (x i) (z i) ≠
      (transfer w (x (i + 1)) (z (i + 1)) : ℤ) - transfer w₀ (x (i + 1)) (z (i + 1))).card ≤ 2 * d := by
  have h := Corridor.runsStmt Corridor.transferStmt Corridor.concatStmt d w₀ w (edits_iff he).1 N x z
    fun i hi => ⟨hx i hi, hz i hi⟩
  simp only [transfer_eq_T]
  rw [Finset.range_eq_Ico]
  exact h

open Classical in
/-- **`lem:count`, part (b)**. "In an ordered list of boxes, `Δ` is not constant on at most `2d` boxes." Difference: none. From the
library: `Corridor.nonconstStmt`. -/
theorem lem_count_b (he : Edits d w₀ w) (l : List Box) (hl : OrderedBoxes l) :
    l.countP (fun B => ¬ B.Const fun x z => (transfer w x z : ℤ) - transfer w₀ x z) ≤ 2 * d := by
  have h := Corridor.nonconstStmt Corridor.transferStmt Corridor.concatStmt d w₀ w (edits_iff he).1
    ((l.filter fun B => ¬ B.Const fun x z => (transfer w x z : ℤ) - transfer w₀ x z).map Box.toLib) ?_ ?_
  · rwa [List.length_map, ← List.countP_eq_length_filter] at h
  · intro b hb
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hb
    have h2 := (List.mem_filter.1 hB).2
    rw [decide_eq_true_eq, Box.const_iff] at h2
    simp only [transfer_eq_T] at h2
    exact ⟨B.toLib_good, h2⟩
  · exact hl.pairwise.sublist (List.filter_sublist.map _)

/-- **`lem:count`, part (c)**. "Let `X₁ × Z₁, X₂ × Z₂, …` be an ordered list of boxes and let each box have its own weights
`ω_i : Z_i → ℤ`. Let `g_i` and `g_i⁰` be the functions (eq:gain) for `C` and `C⁰` on `X_i`. Then the functions `g_i - g_i⁰` have at
most `4d` breaks together." A list element is a box with its weights; the breaks of a function on `X_i = [x₀,x₁]` are counted
by `breaks`. Difference: none. From the library: `Corridor.gainStmt`. -/
theorem lem_count_c (he : Edits d w₀ w) (l : List (Box × (ℕ → ℤ))) (hl : OrderedBoxes (l.map Prod.fst)) :
    (l.map fun Bω => breaks (fun x => gain w Bω.1.z₀ Bω.1.z₁ Bω.2 x - gain w₀ Bω.1.z₀ Bω.1.z₁ Bω.2 x)
      Bω.1.x₀ Bω.1.x₁).sum ≤ 4 * d := by
  have h := Corridor.gainStmt Corridor.transferStmt Corridor.concatStmt d w₀ w (edits_iff he).1
    (l.map fun Bω => (Bω.1.toLib, Bω.2)) ?_ ?_
  · refine le_of_eq_of_le ?_ h
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun Bω _ => ?_
    unfold breaks Corridor.breaks
    refine congrArg Finset.card (Finset.filter_congr fun x hx => ?_)
    have hx' := Finset.mem_Ico.1 hx
    have g1 := Bω.1.h₁
    have g2 := Bω.1.hz
    simp only [Function.comp_apply]
    rw [gain_eq w Bω.2 Bω.1.x₀ Bω.1.x₁ g2 (x := x) (by omega), gain_eq w₀ Bω.2 Bω.1.x₀ Bω.1.x₁ g2 (x := x) (by omega),
      gain_eq w Bω.2 Bω.1.x₀ Bω.1.x₁ g2 (x := x + 1) (by omega), gain_eq w₀ Bω.2 Bω.1.x₀ Bω.1.x₁ g2 (x := x + 1) (by omega)]
    rfl
  · intro j hj
    obtain ⟨Bω, -, rfl⟩ := List.mem_map.1 hj
    exact Bω.1.toLib_good
  · have := hl.pairwise
    rw [List.map_map] at this ⊢
    exact this

/-- An example of the hypothesis: two edits lead from `4 1 5` to `4 2 5` through words. -/
example : Edits 2 [4, 1, 5] [4, 2, 5] :=
  .insert (w₁ := [4]) (w₂ := [5]) (.delete (w₁ := [4]) (w₂ := [5]) (h := 1) (.refl _ ⟨by decide, by decide⟩)) ⟨by decide, by decide⟩

/-- An ordered list of boxes that touch: `[0,1] × [1,2]`, `[1,2] × [2,4]`. -/
example : OrderedBoxes [⟨0, 1, 1, 2, by omega, by omega, by omega, by omega⟩, ⟨1, 2, 2, 4, by omega, by omega, by omega, by omega⟩] := by
  simp [OrderedBoxes]

end RangeLIS.PaperText
