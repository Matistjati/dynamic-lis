module

public import RangeLIS.BelowHalf.OrderDefs

/-!
# Part 3, orders: masks and their ends

A part of a larger file of the development: only what the theorems and tests of this project use, `flip`, `ends_of_box`,
`clampI_mono`, `clamp`, `meets`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Ord

variable {D : ℤ → ℤ → Prop} {a b : ℤ → ℤ}

theorem Box.flip (h : Box D) : Box fun x z => D z x := fun _ _ _ _ _ _ h1 h2 a1 a2 a3 a4 => h h1 h2 a3 a4 a1 a2

/-- **The ends of all rows.** `a z` is a lower bound for the columns in the rows up to `z`, and one of them or at least `U`; `b z` likewise from
above for the rows from `z` on, where `a z` counts as one of them. -/
theorem ends_of_box (h : Box D) {U : ℤ} (hU : ∀ z x, D z x → x < U)
    (a1 : ∀ z w x, w ≤ z → D w x → a z ≤ x) (a2 : ∀ z, a z = U ∨ ∃ w, w ≤ z ∧ D w (a z))
    (b1 : ∀ z w x, z ≤ w → D w x → x < b z) (b2 : ∀ z, b z = a z ∨ ∃ w, z ≤ w ∧ D w (b z - 1)) (ab : ∀ z, a z ≤ b z) : Ends D a b := by
  have ha : Antitone a := fun z w hzw => by
    rcases a2 z with e | ⟨u, hu, hd⟩
    · rcases a2 w with e' | ⟨u', _, hd'⟩
      · omega
      · have := hU _ _ hd'; omega
    · exact a1 w u _ (hu.trans hzw) hd
  refine ⟨ha, fun z w hzw => ?_, ab, fun z x => ⟨fun hd => ⟨a1 z z x le_rfl hd, b1 z z x le_rfl hd⟩, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rcases b2 w with e | ⟨u, hu, hd⟩
    · have := ha hzw; have := ab z; omega
    · have := b1 z u _ (hzw.trans hu) hd; omega
  · rcases b2 z with e | ⟨w, hw, hd⟩
    · omega
    · rcases a2 z with e | ⟨u, hu, hd'⟩
      · have := hU _ _ hd; omega
      · exact h hd' hd hu hw h1 (by omega)

/-! ### Restriction to an interval of columns -/

theorem clampI_mono (c d : ℤ) : Monotone (clampI c d) := fun x y h => by unfold clampI; omega

theorem Ends.clamp (h : Ends D a b) (c d : ℤ) :
    Ends (fun z x => D z x ∧ c ≤ x ∧ x ≤ d) (fun z => clampI c d (a z)) fun z => clampI c d (b z) := by
  refine ⟨fun z w hzw => clampI_mono c d (h.lower hzw), fun z w hzw => clampI_mono c d (h.upper hzw), fun z => clampI_mono c d (h.le z), fun z x => ?_⟩
  have := h.le z
  rw [h.mem z x]; unfold clampI; omega

/-- A restricted slice is not empty iff the slice is not empty and passes two tests, one that stays true and one that stays false. -/
theorem Ends.meets (h : Ends D a b) {c d : ℤ} (hcd : c ≤ d) (z : ℤ) :
    (∃ x, D z x ∧ c ≤ x ∧ x ≤ d) ↔ (∃ x, D z x) ∧ a z ≤ d ∧ c < b z := by
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    have := (h.mem z x).1 h1
    exact ⟨⟨x, h1⟩, by omega, by omega⟩
  · rintro ⟨⟨x, h1⟩, h2, h3⟩
    have := (h.mem z x).1 h1
    exact ⟨max (a z) c, (h.mem z _).2 ⟨by omega, by omega⟩, by omega, by omega⟩

end RangeLIS.BelowHalf.Ord
