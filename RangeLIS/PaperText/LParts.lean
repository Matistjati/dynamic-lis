import RangeLIS.PaperText.LLowGood
import RangeLIS.PaperText.LSpec
import RangeLIS.PaperText.FWholeParts

/-!
# The whole program keeps the bounds, from the contracts of its components

`parts_of`: leaves, low and high rectangles as `Frame.Parts` of the library, so the frame (epochs, copy of the slots, limits, stopping rule) can be used as it is.  **`main_spec`**: `LSpec.MainSpec` holds.
`libLeaf`, `libSmall`, `libFile`: the first instance, with the library's components.
-/

namespace RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood pieceOps innerK)
open RangeLIS.Headline (BelowHalfFor BelowHalf_parts Stores)
open DynLIS.CubeOuter (Price)

variable {ι γ τ ν : Type}

/-- **Leaves, low and high rectangles with one constant and one power of the logarithm**, and the epoch that is made of them. -/
theorem parts_of {leaf : TermOps} {O : PieceOps ι γ τ ν} (hL : LeafGood leaf) (hO : SmallGood O) (a c : ℕ) : ∃ P : Parts a c, P.epoch = epochA leaf O := by
  obtain ⟨V, Pr, hV⟩ := hO
  obtain ⟨Inv, K₀, e₀, h₀⟩ := hL a c
  obtain ⟨K, e, hK⟩ := kit_unit Pr a c
  exact ⟨{
    leaf := leaf
    low := lowA O
    high := highA O
    leafInv := Inv
    lowInv := fun C s t en x φ => LowA V Pr C s t en x φ
    highInv := fun C s t en x φ => HighA V Pr C s t en x φ
    K := K₀ + 3000000 * K ^ 2
    e := e₀ + 2 * e
    leafGood := h₀.mono (by omega) (by omega)
    lowGood := (lowA_good hV hK).mono (by omega) (by omega)
    highGood := (highA_good hV hK).mono (by omega) (by omega) }, rfl⟩

/-- **The bounds for the whole program**, from the contracts alone. -/
theorem main_spec : MainSpec := by
  intro srv St leaf ι γ τ ν O hS hL hO a c
  obtain ⟨P, h⟩ := parts_of hL hO a c
  refine ⟨P.lim, P.e + 3, hS _ _ _ _ _ ?_⟩
  have := BelowHalf_parts P
  rw [h] at this
  have e : P.service = BelowHalf.service (index (epochA leaf O) P.lim (P.e + 3) a c) := congrArg (fun E => BelowHalf.service (index E P.lim (P.e + 3) a c)) h
  rwa [e] at this

/-! ### The first instance: the components of the library -/

/-- The library's file and service. -/
theorem libFile : FileGood BelowHalf.service Stores := fun _ _ _ _ _ h => h

/-- The library's leaves. -/
theorem libLeaf : LeafGood leafTerms := fun a c => by
  obtain ⟨P, V, hG⟩ := Piece.geoGood
  exact ⟨leafInv innerK _ P, _, _, leafGood hG⟩

/-- The library's small piece. -/
theorem libSmall : SmallGood (pieceOps innerK) := by
  obtain ⟨Pr, V, hV⟩ := Piece.pieceGood
  exact ⟨V, Pr, hV⟩

end RangeLIS.PaperText.Below.All
