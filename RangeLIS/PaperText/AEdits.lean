import RangeLIS.PaperText.AWinners

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 13 of paper 1: `lem:one-edit`

The word `w₁w₂` and the word `w₁ h w₂` after the insertion of `h`. The rows of the section "One edit" are the heights
`s = 0, …, n` and one more row `h*` between `h - 1` and `h`. Here a row is an `Option ℕ`: `some s` is the row `s`, `none` is `h*`.
-/

namespace RangeLIS.PaperText

/-- The feasible rows for the pair `(x,z)`: "a row `s` is feasible if `x ≤ s ≤ z`", "the row `h*` is feasible if `x < h ≤ z`". -/
def editF (h x z : ℕ) : Option ℕ → Prop
  | some s => x ≤ s ∧ s ≤ z
  | none => x < h ∧ h ≤ z

/-- The value of a row in the state *with* `h`: `T₁(x,s) + T₂(s,z)`, and for `h*` it is `T₁(x,h-1) + 1 + T₂(h,z)`. -/
noncomputable def editVal (w₁ w₂ : List ℕ) (h x z : ℕ) : Option ℕ → ℤ
  | some s => transfer w₁ x s + transfer w₂ s z
  | none => transfer w₁ x (h - 1) + 1 + transfer w₂ h z

/-- "The function `μ = T' - T` is called the *mask* of the insertion of `h`." -/
noncomputable def mask (w₁ w₂ : List ℕ) (h x z : ℕ) : ℤ :=
  (transfer (w₁ ++ h :: w₂) x z : ℤ) - transfer (w₁ ++ w₂) x z

variable {w₁ w₂ : List ℕ} {h : ℕ}

theorem ins (w₁ w₂ : List ℕ) (h : ℕ) (hw : IsWord (w₁ ++ h :: w₂)) :
    Corridor.EditsAux.Ins (Corridor.T w₁) (Corridor.T w₂) (Corridor.T (w₁ ++ w₂)) (Corridor.T (w₁ ++ h :: w₂)) h :=
  Corridor.EditsAux.ins_word Corridor.transferStmt Corridor.concatStmt w₁ w₂ h hw.nodup

/-- "Both `T` and `T'` are maxima over the same rows". With `h`: "With `h` it is `T'(x,z)`". From the library:
`Corridor.EditsAux.ins_word`. -/
theorem edit_with (hw : IsWord (w₁ ++ h :: w₂)) {x z : ℕ} (hxz : x ≤ z) :
    IsGreatest {v | ∃ r, editF h x z r ∧ editVal w₁ w₂ h x z r = v} (transfer (w₁ ++ h :: w₂) x z : ℤ) := by
  have I := ins w₁ w₂ h hw
  have hold : ∃ r, editF h x z r ∧ editVal w₁ w₂ h x z r = Corridor.T (w₁ ++ w₂) x z := by
    obtain ⟨t, h1, h2, h3⟩ := I.att x z hxz
    exact ⟨some t, ⟨h1, h2⟩, by simp only [editVal, transfer_eq_T]; exact h3.symm⟩
  rw [transfer_eq_T]
  constructor
  · by_cases c : x < h ∧ h ≤ z
    · rcases le_total (Corridor.T (w₁ ++ w₂) x z) (Corridor.T w₁ x (h - 1) + 1 + Corridor.T w₂ h z) with g | g
      · exact ⟨none, c, by rw [I.new x z c.1 c.2, max_eq_right g]; simp only [editVal, transfer_eq_T]⟩
      · rw [I.new x z c.1 c.2, max_eq_left g]; exact hold
    · rw [I.old x z c]; exact hold
  · rintro v ⟨r, hr, rfl⟩
    have hb := I.bit x z
    rcases r with _ | s
    · rw [I.new x z hr.1 hr.2]
      simp only [editVal, transfer_eq_T]
      exact le_max_right _ _
    · have := I.lo x s z hr.1 hr.2
      simp only [editVal, transfer_eq_T]
      omega

/-- "Without `h` the largest value is `T(x,z)`; the row `h*` is not better than the row `h`": its value without `h` is
`T₁(x,h-1) + T₂(h,z)`. -/
theorem edit_without (hw : IsWord (w₁ ++ h :: w₂)) {x z : ℕ} (hxz : x ≤ z) :
    IsGreatest {v | ∃ r, editF h x z r ∧ (editVal w₁ w₂ h x z r - if r = none then 1 else 0) = v}
      (transfer (w₁ ++ w₂) x z : ℤ) ∧
    (x < h → h ≤ z → (transfer w₁ x (h - 1) : ℤ) + transfer w₂ h z ≤ transfer w₁ x h + transfer w₂ h z) := by
  have I := ins w₁ w₂ h hw
  have mono : x < h → Corridor.T w₁ x (h - 1) ≤ Corridor.T w₁ x h := fun _ =>
    Corridor.T_mono_right w₁ x (Nat.sub_le h 1)
  refine ⟨⟨?_, ?_⟩, fun h1 _ => by have := mono h1; simp only [transfer_eq_T]; omega⟩
  · obtain ⟨t, h1, h2, h3⟩ := I.att x z hxz
    exact ⟨some t, ⟨h1, h2⟩, by simp [editVal, transfer_eq_T, h3]⟩
  · rintro v ⟨r, hr, rfl⟩
    rcases r with _ | s
    · have h1 := mono hr.1
      have h2 := I.lo x h z hr.1.le hr.2
      simp only [editVal, transfer_eq_T, ite_true]
      omega
    · have := I.lo x s z hr.1 hr.2
      simp only [editVal, transfer_eq_T, reduceCtorEq, ite_false]
      omega

/-- **`lem:one-edit`, part (a)** (Section "One edit"). "For every feasible pair, `μ(x,z) ∈ {0,1}`. It is `1` if and only if `h*` is
the only best row at `(x,z)` in the state with `h`." `h*` is the only best row if it is feasible and every other feasible row has
a smaller value. Difference: none. -/
theorem lem_one_edit_a (hw : IsWord (w₁ ++ h :: w₂)) (x z : ℕ) (hxz : x ≤ z) :
    (mask w₁ w₂ h x z = 0 ∨ mask w₁ w₂ h x z = 1) ∧
    (mask w₁ w₂ h x z = 1 ↔ editF h x z none ∧
      ∀ r, editF h x z r → r ≠ none → editVal w₁ w₂ h x z r < editVal w₁ w₂ h x z none) := by
  have I := ins w₁ w₂ h hw
  have hm : mask w₁ w₂ h x z = Corridor.T (w₁ ++ h :: w₂) x z - Corridor.T (w₁ ++ w₂) x z := by
    rw [mask, transfer_eq_T, transfer_eq_T]
  rw [hm]
  refine ⟨I.bit x z, fun e => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := I.one e
    refine ⟨⟨a1, a2⟩, fun r hr hne => ?_⟩
    rcases r with _ | s
    · exact absurd rfl hne
    · have := I.lo x s z hr.1 hr.2
      simp only [editVal, transfer_eq_T]
      omega
  · obtain ⟨t, t1, t2, t3⟩ := I.att x z hxz
    have h3 := h2 (some t) ⟨t1, t2⟩ (by simp)
    have h4 := I.new x z h1.1 h1.2
    have h5 := I.bit x z
    simp only [editVal, transfer_eq_T] at h3
    omega

/-- **`lem:one-edit`, part (b)**. "(Rectangle) Let `x ≤ x'` and `z ≤ z'`, and let `μ(x,z) = μ(x',z') = 1`. Then `μ = 1` on
`[x,x'] × [z,z']`." The first claim is from the proof: "all pairs of the rectangle are feasible". Difference: none. From the
library: `Corridor.EditsAux.Ins.mask`. -/
theorem lem_one_edit_b (hw : IsWord (w₁ ++ h :: w₂)) (x x' z z' : ℕ) (h1 : x ≤ x') (h2 : z ≤ z') (hf : x ≤ z)
    (hf' : x' ≤ z') (hm : mask w₁ w₂ h x z = 1) (hm' : mask w₁ w₂ h x' z' = 1) :
    ∀ a b, x ≤ a → a ≤ x' → z ≤ b → b ≤ z' → a ≤ b ∧ mask w₁ w₂ h a b = 1 := by
  have I := ins w₁ w₂ h hw
  simp only [mask, transfer_eq_T] at *
  intro a b g1 g2 g3 g4
  have e := (I.one hm).2.1
  have e' := (I.one hm').1
  exact ⟨by omega, I.mask.box x z x' z' a b hm hm' g1 g2 g3 g4⟩

/-- **`lem:one-edit`, part (c)**. "(Gains) For `x ≤ z₁`, `g_{T'}(x) - g_T(x) ∈ {0,1}`, and the set of the `x` where it is `1` is an
interval or empty." Here `Z = [z₀,z₁]` and `ω : Z → ℤ` is arbitrary. Difference: none. From the library:
`Corridor.EditsAux.Ins.gain_bit` and `gain_convex` (for boxes; the box `[0,z₀] × Z` does not contain all `x ≤ z₁`, so `Z` is
cut here). -/
theorem lem_one_edit_c (hw : IsWord (w₁ ++ h :: w₂)) (z₀ z₁ : ℕ) (hz : z₀ ≤ z₁) (ω : ℕ → ℤ) :
    (∀ x ≤ z₁, gain (w₁ ++ h :: w₂) z₀ z₁ ω x - gain (w₁ ++ w₂) z₀ z₁ ω x = 0 ∨
      gain (w₁ ++ h :: w₂) z₀ z₁ ω x - gain (w₁ ++ w₂) z₀ z₁ ω x = 1) ∧
    ∀ x₁ x x₂, x₁ ≤ x → x ≤ x₂ → x₂ ≤ z₁ →
      gain (w₁ ++ h :: w₂) z₀ z₁ ω x₁ - gain (w₁ ++ w₂) z₀ z₁ ω x₁ = 1 →
      gain (w₁ ++ h :: w₂) z₀ z₁ ω x₂ - gain (w₁ ++ w₂) z₀ z₁ ω x₂ = 1 →
      gain (w₁ ++ h :: w₂) z₀ z₁ ω x - gain (w₁ ++ w₂) z₀ z₁ ω x = 1 := by
  have I := ins w₁ w₂ h hw
  have hg : (bx 0 z₁ z₀ z₁).Good := ⟨Nat.zero_le _, hz, Nat.zero_le _, le_rfl⟩
  have e : ∀ w : List ℕ, ∀ x ≤ z₁, gain w z₀ z₁ ω x = Corridor.gain (Corridor.T w) ω (bx 0 z₁ z₀ z₁) x :=
    fun w x hx => gain_eq w ω 0 z₁ hz hx
  constructor
  · intro x hx
    rw [e _ x hx, e _ x hx]
    exact I.gain_bit ω hg hx
  · intro x₁ x x₂ h1 h2 h3
    rw [e _ x₁ (by omega), e _ x₁ (by omega), e _ x (by omega), e _ x (by omega), e _ x₂ h3, e _ x₂ h3]
    exact I.gain_convex ω hg h1 h2 h3

/-- An example with a mask that is `1` at one pair and `0` at another one: the height `2` between `3 1` and `4`. -/
example : mask [3, 1] [4] 2 0 4 = 1 ∧ mask [3, 1] [4] 2 2 4 = 0 := by
  simp only [mask, transfer_eq_rec]; decide

end RangeLIS.PaperText
