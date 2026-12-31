module

public import RangeLIS.BlockCapValGrid
public import Mathlib.Data.Finset.Order

/-!
# The canonical nodes of a query, and the exact answer of the static-block structure

A part of a larger file of the development: only what the theorems and tests of this project use, `cellList`,
`cellPts_val`, `mem_cellList`.
-/

@[expose] public section

namespace RangeLIS

open Steps

/-! ### The points of an interval of cells -/

/-- The present points of the cells `lo … lo + len − 1`. -/
def cellList (A : Arr) (lo len : ℕ) : List Pt :=
  (List.range' lo len).filterMap (fun i => (get A i).map (fun v => (i, v)))

theorem cellPts_val (A : Arr) : ∀ (len lo : ℕ),
    (cellPts A.toArray lo len).val = cellList A lo len
  | 0, _ => rfl
  | len + 1, lo => by
    have hget : A.toArray.getD lo none = get A lo := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
      unfold get
      cases A[lo]? <;> rfl
    simp only [cellPts, val_bind, val_pure, hget, cellPts_val A len (lo + 1)]
    unfold cellList
    rw [List.range'_succ, List.filterMap_cons]
    cases get A lo <;> rfl

theorem mem_cellList {A : Arr} {lo len : ℕ} {p : Pt} :
    p ∈ cellList A lo len ↔ (lo ≤ p.1 ∧ p.1 < lo + len) ∧ get A p.1 = some p.2 := by
  unfold cellList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hp⟩
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨List.mem_range'_1.1 hi, hv⟩
  · rintro ⟨hi, hp⟩
    exact ⟨p.1, List.mem_range'_1.2 hi, by rw [hp]; rfl⟩

end RangeLIS
