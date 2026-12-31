import RangeLIS.Curve.KSizeHighDefs

/-!
# The size of the stored numbers, high cells: numbers that a weaker predicate does not see (a test)

**Paper:** `sec:formal`, "The size of the numbers".

For each number in the table: a state in which that number is `10 ^ 100`; the weaker condition holds with the bound `9`, and the condition of `flankIn` fails with it.

| number | weaker condition | example |
|---|---|---|
| a score of the static oracle (`Flank.base.tree`) | `Snap.Box` | `score` |
| `w` of a row | `oldNet` | `slot` |
| `n₁` of a row without roles | `oldNet` | `last` |
| `g` of an inner row | `oldNet` | `inner` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High.Holes

open RangeLIS.Curve
open DynLIS.CubeBlock

/-- The weaker condition for a starting tree. -/
def oldNet (B : ℤ) {m : ℕ} (N : Pass.Nest m) : Prop := (N.width : ℤ) ≤ B ∧ ∀ r ∈ N.roles, roleIn B r

def bad : K4.Snap := ⟨0, #[], #[], .node 0 #[⟨10 ^ 100, (none, 0), (none, 0)⟩] .nil .nil⟩

theorem score : K4.Snap.Box 9 bad ∧ ¬ Nums.snap 9 bad := by
  refine ⟨⟨by simp [bad], by simp [bad], by simp [bad]⟩, fun h => ?_⟩
  have h : |(10 ^ 100 : ℤ)| ≤ 9 := (h.2.2.2.1.2.1 ⟨10 ^ 100, (none, 0), (none, 0)⟩ (by simp)).1
  norm_num at h

/-- A row of zeros. -/
def row (w n₁ : ℤ) (g : ℕ) {h : ℕ} (kid : Pass.Nest h) : Pass.Nest (h + 1) := .row w g (fun _ => 0) (fun _ => 0) n₁ (fun _ => 0) fun _ => kid

theorem slot : oldNet 9 (row (10 ^ 100) 0 0 (.zero (h := 0))) ∧ ¬ nestIn 9 (row (10 ^ 100) 0 0 (.zero (h := 0))) := by
  refine ⟨⟨by simp [row, Pass.Nest.width], by simp [row, Pass.Nest.roles]⟩, fun h => ?_⟩
  have h : |(10 ^ 100 : ℤ)| ≤ 9 := (nestIn_row.1 h).1.1
  norm_num at h

theorem last : oldNet 9 (row 0 (10 ^ 100) 0 (.zero (h := 0))) ∧ ¬ nestIn 9 (row 0 (10 ^ 100) 0 (.zero (h := 0))) := by
  refine ⟨⟨by simp [row, Pass.Nest.width], by simp [row, Pass.Nest.roles]⟩, fun h => ?_⟩
  have h : |(10 ^ 100 : ℤ)| ≤ 9 := (nestIn_row.1 h).1.2.2
  norm_num at h

theorem inner_old (g : ℕ) : oldNet 9 (row 0 0 0 (row 0 0 g (.zero (h := 0)))) := by
  refine ⟨by simp [row, Pass.Nest.width], fun r hr => ?_⟩
  simp only [row, Pass.Nest.roles, List.range_zero, List.map_nil, List.nil_append, List.mem_flatMap, List.mem_append, List.mem_map, List.not_mem_nil, and_false, exists_false, or_false] at hr
  obtain ⟨_, _, _, _, rfl⟩ := hr
  simp [Pass.roleOf, roleIn]

theorem inner : oldNet 9 (row 0 0 0 (row 0 0 (10 ^ 100) (.zero (h := 0)))) ∧ ¬ nestIn 9 (row 0 0 0 (row 0 0 (10 ^ 100) (.zero (h := 0)))) := by
  refine ⟨inner_old _, fun h => ?_⟩
  have h : ((10 ^ 100 : ℕ) : ℤ) ≤ 9 := (nestIn_row.1 ((nestIn_row.1 h).2.2.2 0 le_rfl)).1.2.1
  norm_num at h

#print axioms score
#print axioms inner

end RangeLIS.Curve.Size.High.Holes
