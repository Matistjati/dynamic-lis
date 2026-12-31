import RangeLIS.PaperText.KNames
import RangeLIS.BelowHalf.PieceFinal

/-!
# The small piece of the text keeps the contract of `lem:piece`

**`pieceGoodT`**: `pieceT innerK` (`KNameOps.lean`) has the contract `PieceGood` of the library, the one that the routes, the leaves and the kits ask for.  So it goes in where `pieceOps innerK` was, and nothing else changes.  `pieceT_all`: with the live maximum of the text
(`cellAllT`) put in; no hypothesis is left.

The parts: the structures for all inputs (`GeoGood`: partition, short transfers, legs, selectors, preparation of an event) are those of the library, and one input is `namesGoodT`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3

variable {σs σl : Type}

/-- **From all inputs and one input to the piece.**  The price depends only on those of the two parts; `PG` is the price of the common structures. -/
def pieceOfT (PG PN : Price) : {P : Price // ∀ {σs σl : Type} {K : Piece.Inner σs σl} {Inv : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop}
    {VN : Setup → ℕ → Inst σs σl → ℤ → (ℤ → ℤ) → List Point → NameT → Prop}, GeoGood K Inv PG → NamesGoodT K VN PN → PieceGood (pieceT K)
      { geo := fun A s g Z age => Laidout K A (PG.unit A.q.n A.κ) s ∧ Inv A s g Z age
        tick := fun A s t up Z Z' => Brings K A (PG.unit A.q.n A.κ) s t up Z Z'
        name := fun A s i β Z v => VN A (PG.unit A.q.n A.κ) s i β Z v } P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => PG.unit n κ + PN.unit n (PG.unit n κ) := by cheap
  refine ⟨P, fun {σs σl K Inv VN} hG hN => ?_⟩
  intro A hA q Z₀ W I u
  have h := hP q.n A.κ
  beta_reduce at h
  have ug : q.unit PG A.κ ≤ u := Nat.mul_le_mul_right _ (by omega)
  have un : q.unit PN (PG.unit q.n A.κ) ≤ u := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g1, g2⟩ := hG A hA
  refine ⟨⟨g1.1, g1.2.trans (Nat.mul_le_mul_right _ ug)⟩, fun s g Z age hg => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := g2 s g Z age hg.1 hg.2
  have one := hN A (PG.unit q.n A.κ) s hA (geo_big hG _ _) hg.1
  refine ⟨fun i h1 h2 => ?_, fun hc i j a1 a2 a3 => ?_, fun z up Z' ha ht hZ' => ?_, fun i β v h1 h2 hv hc => ?_⟩
  · obtain ⟨n1, -⟩ := one i h1 h2
    exact ⟨n1.1, n1.2.trans un⟩
  · obtain ⟨r1, r2⟩ := e3 hc i j a1 a2 a3
    exact ⟨r1, r2.trans (Nat.mul_le_mul_right _ ug)⟩
  · obtain ⟨⟨r1, r2⟩, r3⟩ := e4 z up Z' ha ht hZ'
    exact ⟨⟨hg.1, r1⟩, r2, r3.trans (Nat.mul_le_mul_right _ ug)⟩
  · obtain ⟨-, n2⟩ := one i h1 h2
    obtain ⟨m1, m2, m3⟩ := n2 Z g β v e1 e2 hv hc
    refine ⟨fun j b1 b2 => ?_, fun up c d => ?_, fun t up Z' ht hc' => ?_⟩
    · obtain ⟨r1, r2⟩ := m1 j b1 b2; exact ⟨r1, r2.trans un⟩
    · obtain ⟨r1, r2⟩ := m2 up c d; exact ⟨r1, r2.trans un⟩
    · obtain ⟨r1, r2⟩ := m3 t up Z' ht hc'; exact ⟨r1, r2.trans un⟩

/-- For any short transfers and legs `K` with the contracts of `lem:general`, and any live maximum with the contract `CellGoodT`. -/
def pieceAnyT {Q PC : Price} (hC : CellGoodT Q PC) (PL PS : Price) : {P : Price // ∀ {σs σl : Type} (K : Piece.Inner σs σl) (V : Keep σs σl), Imported K V PL PS → ∃ V', PieceGood (pieceT K) V' P} := by
  obtain ⟨PE, hE⟩ := oneEdit PL PS
  obtain ⟨PG, hG⟩ := geo_of_one PL PS PE
  obtain ⟨PT, hT⟩ := termGoodT hC
  obtain ⟨PN, hN⟩ := namesGoodT hT
  obtain ⟨P, hP⟩ := pieceOfT PG PN
  exact ⟨P, fun K V hin => ⟨_, hP (hG K V hin (hE K V hin)) (hN _ _ K)⟩⟩

/-- **The small piece of the text keeps the contract**, for any live maximum with `CellGoodT`. -/
def pieceGoodT {Q PC : Price} (hC : CellGoodT Q PC) : {P : Price // ∃ V, PieceGood (pieceT innerK) V P} := by
  obtain ⟨PL, PS, hin⟩ := inner_is
  obtain ⟨P, hP⟩ := pieceAnyT hC PL PS
  refine ⟨P, ?_⟩
  obtain ⟨V, hin⟩ := hin
  exact hP innerK V hin

/-- **`lem:piece` for the program of the text**, with the live maximum of a section of an earlier version of the text: no hypothesis. -/
def pieceT_all : {P : Price // ∃ V, PieceGood (pieceT innerK) V P} := pieceGoodT cellAllT.2.2

end RangeLIS.PaperText.Below
