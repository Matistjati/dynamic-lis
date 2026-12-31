module

public import RangeLIS.InstanceRun
public import RangeLIS.NodeUpdate
public import RangeLIS.NodeCost

/-!
# The capped kernel tree stays true over a run of assignments

A part of a larger file of the development: only what the theorems and tests of this project use, `kt_mem_pts`.
-/

@[expose] public section

namespace RangeLIS

/-! ### Helpers: slots, single positions, the shape of `posTree` -/

theorem kt_mem_pts {a : Arr} {l r : ℕ} {p : Pt} :
    p ∈ pts a l r ↔ l ≤ p.1 ∧ p.1 ≤ r ∧ get a p.1 = some p.2 := by
  obtain ⟨i, v⟩ := p
  simp only [pts, List.mem_filterMap, List.mem_range', Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨k, hk, rfl⟩, u, hu, rfl, rfl⟩
    refine ⟨by simp, by simp; omega, by simpa using hu⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨i, ⟨i - l, by omega, by simp; omega⟩, v, h3, rfl, rfl⟩

end RangeLIS
