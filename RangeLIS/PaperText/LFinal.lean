import RangeLIS.PaperText.LAll
import RangeLIS.PaperText.GFileService
import RangeLIS.PaperText.HLeafGood
import RangeLIS.PaperText.KPiece
import RangeLIS.PaperText.IText

/-!
# `thm:below` for the program of the text, with all its own components

`textT K e a c`: the whole program.  Its components, and where they are in the text:

* `TextFile.serviceT`: the file with one record for each element, and its slots (a section of an earlier version of the text, `lem:file`);
* `leafT smallT`: a leaf is a small piece, and its points are in a search tree by slots (a section of an earlier version of the text, *Leaves*);
* `smallT`: the small piece of `lem:piece` (a section of an earlier version of the text, a section of an earlier version of the text) with the live maximum of `lem:live`, and with the legs of a layer as in `lem:general` (`innerT`);
* `highA`, `lowA`: high and low rectangles (a section of an earlier version of the text, a section of an earlier version of the text) with the division of `lem:tiling`;
* the epochs, the copy of the slots, the limits and the stopping rule of a section of an earlier version of the text (`epochOps`, `index`), with the outer partition and the layers (`partS`, `layersS`), are those of the library.

**`thm_below_text`** is the theorem.  No hypothesis is left.
-/

namespace RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open RangeLIS.BelowHalf.Odds (numBits)
open TextFile (serviceT)

/-- The small piece of the text. -/
abbrev smallT := pieceT innerT

/-- **`lem:piece`** for it. -/
theorem smallT_good : SmallGood smallT := by
  obtain ⟨PL, PS, hin⟩ := innerT_is
  obtain ⟨P, hP⟩ := pieceAnyT cellAllT.2.2 PL PS
  obtain ⟨V, hin⟩ := hin
  obtain ⟨V', h⟩ := hP _ V hin
  exact ⟨V', P, h⟩

/-- The leaves of the text, for any small piece with its contract. -/
theorem leafT_all {ι γ τ ν : Type} {O : Piece.PieceOps ι γ τ ν} (hO : SmallGood O) : LeafGood (leafT O) := fun a c => by
  obtain ⟨V, P, hV⟩ := hO
  exact ⟨_, _, _, leafT_good hV⟩

/-- The file of the text. -/
theorem fileT_good : FileGood serviceT TextFile.StoresT := TextFile.below_T

/-- **The program of the text.**  `K`, `e`: the limits `K·lg^e n·S` and `K·lg^e n·R⁹`; `a`, `c`: the exponents for the random numbers. -/
def textT (K e a c : ℕ) : Service (List Bool) := textAll serviceT (leafT smallT) smallT K e a c

/-- **`thm:below`, for the program of the text.**  `BelowText` has the sentences of the theorem, see `LAll.lean` and `thm_below_program`. -/
theorem thm_below_text (B : ℝ) (hB : 1 ≤ B) : BelowText textT (TextFile.StoresT (epochA (leafT smallT) smallT)) B :=
  thm_below_all fileT_good (leafT_all smallT_good) smallT_good B hB

end RangeLIS.PaperText.Below.All
