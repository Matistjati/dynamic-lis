import RangeLIS.Curve.KFromKit

/-!
# A cell of a small triangle in the kit of its group

**Paper:** `lem:small`, `lem:small-lists`.

`small_kit`: if the place of the term `C` has the cell `c` of a small triangle, then the kit of the group and the kit of the cell alone (`SmallTool.one`) have the same programs for `C`.  With `HighTerm.alike`, `FlatTerm.alike`, `Renews.alike` the claims of the contract go over.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

variable {T : Tools} {A A' : Maker} {C : Term}

theorem small_kit (s : GroupSt T A A') (c : T.small.High ⊕ T.small.Flat) (hc : s.cells[C.name]? = some (smallCell c)) : let k := T.small.one c s.fx.sd.n s.fx.b
    (s.terms.high C = k.high C ∧ s.terms.stand C = k.stand C) ∧ (k.high C = true → HighAlike k s.terms C) ∧ (k.high C = false → FlatAlike k s.terms C) := by
  rcases c with x | x
  · have h1 : s.hi C = some (.inl x) := by unfold GroupSt.hi; rw [hc]; rfl
    refine ⟨⟨?_, ?_⟩, fun _ => ?_, fun h => by cases h⟩
    · simp only [GroupSt.terms, GroupSt.kit, h1]; rfl
    · simp only [GroupSt.terms, GroupSt.kit, h1]; rfl
    · refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, fun t => ?_⟩ <;> simp only [GroupSt.terms, GroupSt.kit, h1]
      all_goals first | rfl | exact ⟨rfl, fun _ => rfl⟩
  · have h1 : s.hi C = none := by unfold GroupSt.hi; rw [hc]; rfl
    have h2 : s.fl C = some (.inl x) := by unfold GroupSt.fl; rw [hc]; rfl
    refine ⟨⟨?_, ?_⟩, fun h => (by cases h), fun _ => ?_⟩
    · simp only [GroupSt.terms, GroupSt.kit, h1]; rfl
    · simp only [GroupSt.terms, GroupSt.kit, h1]; rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, fun t => ?_⟩ <;> simp only [GroupSt.terms, GroupSt.kit, h1, h2]
      all_goals first | rfl | exact ⟨rfl, rfl⟩

end RangeLIS.Curve.Ind.Comp
