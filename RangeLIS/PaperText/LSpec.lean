import RangeLIS.PaperText.LOps
import RangeLIS.Headline.BelowHalf

/-!
# What the components of the whole program have to keep (contracts and statements, no proofs)

`textAll srv leaf O K e a c` (`LOps.lean`) has three components.

| Component | Contract | From | First instance |
|---|---|---|---|
| `srv`: file and operations | `FileGood srv St` | `serviceT`, `StoresT` (`GFileService.lean`) | `service`, `Stores` |
| `leaf`: the leaves | `TermGood leaf Inv .leaf K e` for some `Inv`, `K`, `e` | `leafT O` (`HLeafGood.lean`) | `leafTerms` |
| `O`: the small piece | `PieceGood O V P` for some `V`, `P` | `pieceT` (`KPiece.lean`), with the cells of `JCell.lean` | `pieceOps innerK` |

`MainSpec` is what I prove from the contracts alone.  Then the theorem of the paper for the new program is one line: `main _ _ fileGood _ _ pieceGood leafGood`.
-/

namespace RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (Service Index Policy)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Env TermOps EpochOps index TermGood Ctx)
open RangeLIS.Headline (BelowHalfFor Stores)
open DynLIS.CubeOuter (Price)

/-- What is stored, for an epoch with the operations `O`: a tape, the first array, the policy, the number `s` of requests, and the number `M` of words that is never exceeded. -/
abbrev StoreSpec := EpochOps → ℕ → ℕ → ℕ → ℕ → List Bool → List ℤ → Policy → ℕ → ℕ → Prop

/-- **The contract of the file**: what holds for the library's `service` with an index holds for `srv` with the same index, where `St` says what `srv` stores.  For `serviceT` and `StoresT` this is `below_T` (`GFileService.lean`). -/
def FileGood (srv : Index (List Bool) → Service (List Bool)) (St : StoreSpec) : Prop :=
  ∀ (E : EpochOps) (K e a c : ℕ), BelowHalfFor a c (BelowHalf.service (index E K e a c)) (Stores E K e a c) → BelowHalfFor a c (srv (index E K e a c)) (St E K e a c)

/-- **The contract of the leaves**, for each number of operations and each error. -/
def LeafGood (leaf : TermOps) : Prop := ∀ a c : ℕ, ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) leaf Inv .leaf K e

/-- **The contract of the small piece.** -/
def SmallGood {ι γ τ ν : Type} (O : PieceOps ι γ τ ν) : Prop := ∃ (V : PieceInv ι γ τ ν) (P : Price), PieceGood O V P

/-- What follows from the contracts: the bounds of `Headline.BelowHalf` for the whole program.  `thm:below` in its own words is made from this, as `thm_below_program` from `text_below`. -/
def MainSpec : Prop := ∀ (srv : Index (List Bool) → Service (List Bool)) (St : StoreSpec) (leaf : TermOps) {ι γ τ ν : Type} (O : PieceOps ι γ τ ν), FileGood srv St → LeafGood leaf → SmallGood O →
  ∀ a c : ℕ, ∃ K e : ℕ, BelowHalfFor a c (textAll srv leaf O K e a c) (St (epochA leaf O) K e a c)

end RangeLIS.PaperText.Below.All
