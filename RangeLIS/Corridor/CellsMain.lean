module

public import RangeLIS.Corridor.SizeMain

/-!
# The deterministic range-LIS program stores `(n + E + 1) Φ` cells

A part of a larger file of the development: only what the theorems and tests of this project use, `changed_le`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor.Cells

open Steps Wrap Worst

/-- The cells of a list `touched`: each cell once. -/
theorem changed_le {n : ℕ} {rs : List (ℕ × Option ℤ)} {l : List ℕ} (h : l.Nodup) (hm : ∀ x, x ∈ l ↔ x ∈ touched n rs) : l.length ≤ n := by
  have h1 : l.toFinset ⊆ Finset.range n := fun x hx => Finset.mem_range.2 (mem_touched.1 ((hm x).1 (List.mem_toFinset.1 hx))).1
  have h2 := Finset.card_le_card h1
  rwa [List.toFinset_card_of_nodup h, Finset.card_range] at h2

end RangeLIS.Corridor.Cells
