import RangeLIS.PaperText.FWholeLowGood
import RangeLIS.Headline.BelowHalf

/-!
# The program of the text, `textS`, and the contracts of its parts

`textS K e a c` is one counted program: the file of `lem:file` (`buildS`, `assignS`), the random numbers, and the epochs of a section of an earlier version of the text:

* *Epoch* (`epochOps.opn`): `partS` finds the outer terms, with their spans and the points of each, `P = S²`, `V = H`; for each leaf a small piece (`leafTerms`), for each high rectangle its layers and both routes of each layer (`highW`), for each low
  rectangle its division, both routes and `Save` (`lowW`).
* *Assign*: for each event of the file, for each outer term whose span contains its height: the small piece, the routes, the log and `Save` after `G` events; `Epoch` after `E` events.
* *Query*: `findS` finds the outer term of the pair; it is read by its small piece, by `askRows` (the best offer of all pivots), or by `queryT` (`LowQuery`).
* *All outcomes*: the limits and the stopping rule (`stopS`, `meterS`).

`exists_text_parts`: the three kinds of terms keep their contracts.  The theorem is `thm_below_program` in `FWhole.lean`.
-/

namespace RangeLIS.PaperText.Below
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open RangeLIS.BelowHalf.Piece (innerK pieceOps)
open RangeLIS.Headline (BelowHalfFor BelowHalf_parts Stores)

/-- An epoch of the text: the outer partition with a structure for each term. -/
def epochW : EpochOps := epochOps (joinT leafTerms lowW highW)

/-- **The program.**  `a`: at most `n^a` operations; `c`: the error is at most `n^(-c)`; `K`, `e`: the constant and the power of the logarithm in the limits. -/
def textS (K e a c : ℕ) : Service (List Bool) := service (index epochW K e a c)

/-- **The leaves, the low and the high rectangles of the text keep their contracts**, with one constant and one power of the logarithm. -/
theorem text_parts_of {VG : _ → _ → _ → _ → _ → Prop} {PG : DynLIS.CubeOuter.Price} (hG : Piece.GeoGood innerK VG PG) (a c : ℕ) : ∃ P : Parts a c, P.epoch = epochW ∧ P.service = textS P.lim (P.e + 3) a c := by
  obtain ⟨Pr, V, hV⟩ := Piece.pieceGood
  obtain ⟨K, e, hK⟩ := kit_unit Pr a c
  let P : Parts a c := {
    leaf := leafTerms
    low := lowW
    high := highW
    leafInv := leafInv innerK VG PG
    lowInv := fun C s t en x φ => LowW V Pr C s t en x φ
    highInv := fun C s t en x φ => HighW V Pr C s t en x φ
    K := 4 * leafK a c PG + 3000000 * K ^ 2
    e := leafE PG + 2 * e
    leafGood := (show TermGood leafTerms (leafInv innerK VG PG) .leaf _ _ from leafGood hG).mono (by omega) (by omega)
    lowGood := (lowW_good hV hK).mono (by omega) (by omega)
    highGood := (highW_good hV hK).mono (by omega) (by omega) }
  have h : P.epoch = epochW := rfl
  exact ⟨P, h, congrArg (fun O => BelowHalf.service (index O P.lim (P.e + 3) a c)) h⟩

theorem exists_text_parts (a c : ℕ) : ∃ P : Parts a c, P.epoch = epochW ∧ P.service = textS P.lim (P.e + 3) a c := by
  obtain ⟨_, _, hG⟩ := Piece.geoGood
  exact text_parts_of hG a c

/-- The bounds of the library for this program. -/
theorem text_below (a c : ℕ) : ∃ K e : ℕ, BelowHalfFor a c (textS K e a c) (Stores epochW K e a c) := by
  obtain ⟨P, h1, h2⟩ := exists_text_parts a c
  exact ⟨P.lim, P.e + 3, h2 ▸ h1 ▸ BelowHalf_parts P⟩

end RangeLIS.PaperText.Below
