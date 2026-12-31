module

public import RangeLIS.BelowHalf.PieceCBuild
public import RangeLIS.BelowHalf.PieceCEdit
public import RangeLIS.CubeOuter.Final

/-!
# Part 7, the geometry of a small piece: the contract, and the imported indices

* **`geo_of_one`**: `GeoGood` from the edit of one term (`OneEdit`).
* `innerK`, **`inner_is`**: the indices that are imported, those of `CubeBlock`, with their contracts `LegsGoodS` and `ShortGoodS` (`inner_good` in `CubeOuter/Final.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open DynLIS.CubeOuter (Price legsAt shortsAt inner_good)

/-- **The geometry**, from the edit of one term. -/
def geo_of_one (PL PS PE : Price) : {P : Price // ∀ {σs σl : Type} (K : Inner σs σl) (V : Keep σs σl), Imported K V PL PS → OneEdit K V PE → GeoGood K (Inv V) P} := by
  obtain ⟨P₁, h₁⟩ := buildGood PL PS
  obtain ⟨P₂, h₂⟩ := rawGood PL PS
  obtain ⟨P₃, h₃⟩ := edit_of_one PL PS PE
  obtain ⟨P, hP⟩ := geo_of_parts PL PS P₁ P₂ P₃
  exact ⟨P, fun K V H h => hP K V H (h₁ K V H) (h₂ K V H) (h₃ K V H h)⟩

/-- The imported indices. -/
def innerK := (⟨fun q => shortsAt q.n q.x₀ q.x₁, fun q => legsAt q.T q.n q.x₀ q.x₁⟩ : Inner _ _)

/-- **They keep their contracts.** -/
def inner_is : Σ' PL : Price, {PS : Price // ∃ V, Imported innerK V PL PS} := by
  obtain ⟨PL, PS, h⟩ := inner_good
  refine ⟨PL, PS, ?_⟩
  obtain ⟨linv, sinv, h⟩ := h
  exact ⟨⟨fun q => linv q.T q.n q.x₀ q.x₁, fun q => sinv q.T q.n q.x₀ q.x₁⟩, fun q => (h q.T q.n q.x₀ q.x₁).1, fun q => (h q.T q.n q.x₀ q.x₁).2⟩

end RangeLIS.BelowHalf.Piece
