module

public import RangeLIS.BlockCapDefs
public import RangeLIS.StaticCost

/-!
# Steps of one block (static-block capped structure): build, canonical nodes, fold

A part of a larger file of the development: only what the theorems and tests of this project use, `cellPts_cost`,
`cellPts_length_le`.
-/

@[expose] public section

namespace RangeLIS.BlockCapCost

open Steps

/-! ### Building -/

theorem cellPts_cost (A : Array (Option ℤ)) : ∀ len lo, (cellPts A lo len).cost = len + 1
  | 0, _ => rfl
  | len + 1, lo => by
    simp only [cellPts, cost_bind, cost_tick, cost_pure, cellPts_cost A len (lo + 1)]; omega

theorem cellPts_length_le (A : Array (Option ℤ)) :
    ∀ len lo, (cellPts A lo len).val.length ≤ len
  | 0, _ => by simp [cellPts]
  | len + 1, lo => by
    have ih := cellPts_length_le A len (lo + 1)
    simp only [cellPts, val_bind, val_pure]
    rcases A.getD lo none with _ | v
    · simp only; omega
    · simp only [List.length_cons]; omega

end RangeLIS.BlockCapCost
