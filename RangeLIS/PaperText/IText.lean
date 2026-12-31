import RangeLIS.PaperText.IInner
import RangeLIS.PaperText.ILegsFast
import RangeLIS.PaperText.NSide

/-!
# The structures for all inputs of a small piece, with the program of the text for one side of a layer

`innerT`: `lem:general` (a) = one strip (`shortOps`), (b) = the legs (`legOps`) on the side `legsT` (`NSide.lean`).  No hypothesis is left: `innerT_is`, `geoGoodT`, `lem_general_b_text`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.PaperText.E DynLIS.CubeOuter DynLIS.CubeBlock RangeLIS.BelowHalf.Piece
open RangeLIS.PaperText.Cube (legsT sideGoodT)

/-- **The short transfers and the legs of the text.** -/
def innerT := innerWith legsT

/-- They keep the contracts that a small piece asks for (`pieceAnyT` in `KPiece.lean` takes this). -/
def innerT_is : Σ' PL : Price, {PS : Price // ∃ V, Imported innerT V PL PS} := innerWith_is (sideGoodT.2.imp fun _ h => h.good)

/-- And `GeoGood`. -/
def geoGoodT : {P : Price // ∃ V, GeoGood innerT (Inv V) P} := geoGoodWith (sideGoodT.2.imp fun _ h => h.good)

/-- The legs of a small piece are those of `lem_general_b_text`. -/
theorem innerT_legs (q : Spot) : innerT.legs q = legOps legsT q.T q.n q.x₀ q.x₁ := rfl

/-- The short transfers are those of `lem_general_a_full`. -/
theorem innerT_short (q : Spot) : innerT.shorts q = shortsAt q.n q.x₀ q.x₁ := rfl

/-- **`lem:general` (b)** for the program of the text, with the bounds of the text: build `Õ(m+1)`, event `Õ(S+(r+1)(1+2^k))`, one value `Õ(1)` in every state.  Difference to the text: none. -/
theorem lem_general_b_text : ∃ C e : ℕ, ∀ (n S T k r : ℕ) (a b α β : ℤ) (P : ℕ → Finset E.Pt) (p : ℤ → E.Pt), 1 ≤ S → History a b α β S T P → len (P 0) ≤ 800 * 2 ^ k * S →
    Fits n a b α β (P 0) → Anti r p → (∀ i : ℤ, 1 ≤ i → i ≤ r → p i ∈ P 0) → ∀ X, E.Lists T P X → let O := legOps legsT S n a b
    ∃ s : ℕ → _, s 0 = (O.build (win α β k) (X 0) (pivList r p)).val ∧ (O.build (win α β k) (X 0) (pivList r p)).cost ≤ C * lg n ^ e * ((P 0).card + 1) ∧
      (∀ t ≤ T, ∀ i : ℕ, i < r →
        (∀ x, α ≤ x → x ≤ (p (i + 1)).2 → (O.readF (s t) i x).val = ch (P t) (a, x) (p (i + 1)) ∧ (O.readF (s t) i x).cost ≤ C * lg n ^ e) ∧
        ∀ z, (p (i + 1)).2 ≤ z → z ≤ β → (O.readB (s t) i z).val = ch (P t) (p (i + 1)) (b, z) ∧ (O.readB (s t) i z).cost ≤ C * lg n ^ e) ∧
      ∀ t < T, ∃ (c : E.Pt) (add : Bool), IsEvent P t c add ∧ let q := O.event (s t) c add
        s (t + 1) = q.val.2.1 ∧ q.cost ≤ C * lg n ^ e * (S + (r + 1) * (1 + 2 ^ k)) ∧ ∀ i : ℕ, i < r → ∃ o, q.val.2.2[i]? = some o ∧
          (∀ x, α ≤ x → x ≤ (p (i + 1)).2 → (ch (P t) (a, x) (p (i + 1)) ≠ ch (P (t + 1)) (a, x) (p (i + 1)) ↔ ∃ B ∈ o.1, B.Row x)) ∧
          ∀ z, (p (i + 1)).2 ≤ z → z ≤ β → (ch (P t) (p (i + 1)) (b, z) ≠ ch (P (t + 1)) (p (i + 1)) (b, z) ↔ ∃ I ∈ o.2, I.At z) := by
  obtain ⟨inv, h⟩ := sideGoodT.2
  exact lem_general_b_full legsT h

end RangeLIS.PaperText.Below
