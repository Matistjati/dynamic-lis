import RangeLIS.PaperText.CArray

/-! # The sets of tails: "So `f_k(z)` is computed …", "So one tail moves" -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-- The set `{z ≥ 1 : f(z) > f(z-1)}` of the tails of a profile. -/
def tailsOf (Y : ℕ) (f : ℕ → ℕ) : Finset ℕ := (Icc 1 Y).filter fun z => f (z-1) < f z

/-- The number of tails `≤ z` is `f(z)`. -/
theorem cnt_tailsOf {Y : ℕ} {f : ℕ → ℕ} (hf : IsProf Y f) : ∀ z ≤ Y, cnt (tailsOf Y f) z = f z := by
  intro z; induction z with
  | zero =>
    intro _; rw [hf.1, cnt, filter_eq_empty_iff.2 fun x hx => ?_, card_empty]
    have := (mem_Icc.1 (mem_filter.1 hx).1).1; omega
  | succ z ih =>
    intro hz
    have h1 := hf.2 z hz; have h2 := ih (by omega)
    have h3 : (tailsOf Y f).filter (· ≤ z+1) = if f z < f (z+1) then insert (z+1) ((tailsOf Y f).filter (· ≤ z)) else (tailsOf Y f).filter (· ≤ z) := by
      ext x; split_ifs with h <;> simp only [tailsOf, mem_filter, mem_insert, mem_Icc] <;> constructor
      · rintro ⟨⟨a, b⟩, d⟩
        rcases d.eq_or_lt with e | e
        · exact Or.inl e
        · exact Or.inr ⟨⟨a, b⟩, by omega⟩
      · rintro (e | ⟨⟨a, b⟩, d⟩)
        · subst e; exact ⟨⟨⟨by omega, hz⟩, by simpa using h⟩, le_rfl⟩
        · exact ⟨⟨a, b⟩, by omega⟩
      · rintro ⟨⟨a, b⟩, d⟩
        refine ⟨⟨a, b⟩, ?_⟩
        by_contra e
        have : x = z + 1 := by omega
        subst this; exact h (by simpa using b)
      · rintro ⟨⟨a, b⟩, d⟩; exact ⟨⟨a, b⟩, by omega⟩
    unfold cnt at h2 ⊢; rw [h3]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), h2]; omega
    · rw [h2]; omega

theorem card_tailsOf {Y : ℕ} {f : ℕ → ℕ} (hf : IsProf Y f) : #(tailsOf Y f) = f Y := by
  rw [← cnt_tailsOf hf Y le_rfl, cnt]; congr 1
  exact (filter_true_of_mem fun x hx => (mem_Icc.1 (mem_filter.1 hx).1).2).symm

theorem tailsOf_congr {Y : ℕ} {f g : ℕ → ℕ} (h : ∀ z ≤ Y, f z = g z) : tailsOf Y f = tailsOf Y g := by
  refine filter_congr fun z hz => ?_
  have := mem_Icc.1 hz; rw [h z this.2, h (z-1) (by omega)]

/-- "If `I_k = [z₁,z₂]` is not empty, then in the step from `f↓` to `f↑` the value `z₁` becomes a tail, and `z₂+1` is no tail any more (if `z₂ < Y`). So one
tail moves." The first claim is about `z₁` and `z₂+1`, the second and third say that `moveTail` does this, in both directions. -/
theorem tail_moves {Y a b : ℕ} {f g : ℕ → ℕ} (hf : IsProf Y f) (hg : IsProf Y g) (hab : a ≤ b) (hb : b ≤ Y)
    (h : ∀ z ≤ Y, g z = f z + if a ≤ z ∧ z ≤ b then 1 else 0) :
    (a ∉ tailsOf Y f ∧ a ∈ tailsOf Y g ∧ (b < Y → b + 1 ∈ tailsOf Y f ∧ b + 1 ∉ tailsOf Y g)) ∧
    moveTail Y true a b (tailsOf Y f) = tailsOf Y g ∧ moveTail Y false a b (tailsOf Y g) = tailsOf Y f := by
  have ha1 : 1 ≤ a := by
    by_contra h0
    have := h 0 (Nat.zero_le _); rw [hf.1, hg.1, ite_eq_left ⟨by omega, by omega⟩] at this; omega
  have ha := h a (by omega); rw [ite_eq_left ⟨le_rfl, hab⟩] at ha
  have ha' := h (a-1) (by omega); rw [ite_eq_right (by omega), add_zero] at ha'
  have fa := hf.2 (a-1) (by omega); have ga := hg.2 (a-1) (by omega)
  rw [Nat.sub_add_cancel ha1] at fa ga
  have hb0 := h b hb; rw [ite_eq_left ⟨hab, le_rfl⟩] at hb0
  have A1 : a ∉ tailsOf Y f := fun h' => by have := (mem_filter.1 h').2; omega
  have A2 : a ∈ tailsOf Y g := mem_filter.2 ⟨mem_Icc.2 ⟨ha1, by omega⟩, by omega⟩
  have B : b < Y → b + 1 ∈ tailsOf Y f ∧ b + 1 ∉ tailsOf Y g := fun hlt => by
    have h1 := h (b+1) hlt; rw [ite_eq_right (by omega), add_zero] at h1
    have h2 := hf.2 b hlt; have h3 := hg.2 b hlt
    refine ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hlt⟩, by rw [Nat.add_sub_cancel]; omega⟩, fun h' => ?_⟩
    have := (mem_filter.1 h').2; rw [Nat.add_sub_cancel] at this; omega
  have R : ∀ z, z ≠ a → z ≠ b + 1 → (z ∈ tailsOf Y f ↔ z ∈ tailsOf Y g) := fun z h1 h2 => by
    simp only [tailsOf, mem_filter, mem_Icc]
    refine and_congr_right fun hz => ?_
    have h3 := h z hz.2; have h4 := h (z-1) (by omega)
    by_cases h5 : a ≤ z ∧ z ≤ b
    · rw [ite_eq_left h5] at h3; rw [ite_eq_left (by omega)] at h4; omega
    · rw [ite_eq_right h5] at h3; rw [ite_eq_right (by omega)] at h4; omega
  have N : ∀ {f : ℕ → ℕ}, ¬ b < Y → b + 1 ∉ tailsOf Y f := fun h1 h' => by have := (mem_Icc.1 (mem_filter.1 h').1).2; omega
  refine ⟨⟨A1, A2, B⟩, ?_, ?_⟩
  · ext z; simp only [moveTail, if_true, mem_insert, mem_erase]
    by_cases h1 : z = a
    · simp [h1, A2]
    · by_cases h2 : z = b + 1
      · subst h2
        have : b + 1 ∉ tailsOf Y g := by by_cases hlt : b < Y; exacts [(B hlt).2, N hlt]
        simp [h1, this]
      · simp [h1, h2, R z h1 h2]
  · ext z; simp only [moveTail, Bool.false_eq_true, if_false]
    by_cases hlt : b < Y
    · rw [ite_eq_left hlt, mem_insert, mem_erase]
      by_cases h1 : z = a
      · subst h1; simp only [ne_eq, not_true, false_and, or_false, A1, iff_false]; omega
      · by_cases h2 : z = b + 1
        · simp [h2, (B hlt).1]
        · simp [h1, h2, R z h1 h2]
    · rw [ite_eq_right hlt, mem_erase]
      by_cases h1 : z = a
      · simp [h1, A1]
      · by_cases h2 : z = b + 1
        · subst h2; simp [N hlt]
        · simp [h1, R z h1 h2]

end RangeLIS.PaperText.Cube
