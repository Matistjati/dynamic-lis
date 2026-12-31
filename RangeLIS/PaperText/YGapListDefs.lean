import RangeLIS.PaperText.YGapOps
import RangeLIS.PaperText.XGapLay

/-!
# The whole array with insertions, deletions, assignments and empty places: the program

A list of at most `n` places, each with an integer or empty. An operation (`XGap.Edit`, `XGapLayDefs.lean`) inserts a place in front of the place `i`, deletes the place `i`, or gives it a new content, an integer or empty; places are numbered from 0. After each operation the length of a longest strictly
increasing subsequence of the whole list is reported.

**The program.** The list lies in the array with gaps of `XGapLayDefs.lean`: `slotN n ≤ 12 n` cells, and an operation is a list of assignments to cells (`editG`), at most `5 lg² n` on average. The cells are the positions of the array of
`YGapOps.lean`: an operation of the list is **one** operation there, with one report. A gap and an empty place are both an empty position. An operation that changes no cell writes the `⊥` at position 1 of the new array once more, which changes nothing, to get a report.

The adversary sees the reports and chooses the next operation. For the array below, this is an adversary again (`advL`): the layout after some operations is a function of the reports (`layAt`).
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GapList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit editG startG cellsG readM)

/-! ## Lists and adversaries -/

/-- The values that an operation brings are at most `U` in absolute value. Every place may be named, also one that does not exist. -/
def EditOk (U : ℕ) : Edit → Prop
  | .ins _ c => ∀ v, c = some v → |v| ≤ U
  | .del _ => True
  | .set _ c => ∀ v, c = some v → |v| ≤ U

/-- An adversary: a function from the reports so far (the oldest first) to the next operation. -/
def IsAdvL (U : ℕ) (adv : List ℕ → Edit) : Prop := ∀ r, EditOk U (adv r)

/-- The list after `i` operations, if the reports are `r`. (`Edit.after n`: an insertion into a list with `n` places changes nothing.) -/
def listAt (n : ℕ) (xs : List (Option ℤ)) (adv : List ℕ → Edit) (r : List ℕ) : ℕ → List (Option ℤ)
  | 0 => xs
  | i+1 => (adv (r.take i)).after n (listAt n xs adv r i)

/-! ## The programs -/

/-- A change of a slot as a pair of `YGapOps.lean`: cells are numbered from 0, positions from 1. -/
def up (m : ℕ × Option ℤ) : ℕ × Option ℤ := ((readM m).1 + 1, (readM m).2)

section generic
variable {σ : Type} (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ))

/-- **One operation with its report**: the layout, and the assignments. -/
def editS (e : Edit) (S : GapSt × σ) : Steps ((GapSt × σ) × ℕ) := do
  tick
  let A ← editG S.1 e
  let ms ← mapL up A.2
  let s ← Gap.opS U B ms S.2
  return ((A.1, s.1), s.2)

/-- **The run**: the state and the list of the reports after `i` operations. -/
def runS (S0 : GapSt × σ) (adv : List ℕ → Edit) : ℕ → Steps ((GapSt × σ) × List ℕ)
  | 0 => return (S0, [])
  | i+1 => do
    let r ← runS S0 adv i
    let s ← editS U B (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

end generic

variable (n : ℕ)

/-- The layout, and the array of its cells (cell `h` for position `h`, cell 0 is not used). -/
def layS (xs : List (Option ℤ)) : Steps (GapSt × Array (Option ℤ)) := do
  tick
  let G ← startG n xs
  let c ← cellsG G
  let a ← toArrayL (none :: c)
  return (G, a)

/-- **Preprocessing**; Theorem 1.1 of paper 1: the random numbers, the layout, and the structure for `slotN n` positions. -/
noncomputable def preW (P : Whole.Parts) (U Q : ℕ) (ω : Coins (Gap.par (slotN n) U).M Q) (xs : List (Option ℤ)) :
    Steps (Array ℕ × GapSt × WSt (Gap.par (slotN n) U) Q (Whole.cubeScores P (Gap.par (slotN n) U) (Gap.par_one (slotN n) U)) (Whole.cubeDict P (Gap.par (slotN n) U))) := do
  let g ← layS n xs
  let T ← Gap.preW P (slotN n) U Q ω g.2
  return (T.1, g.1, T.2)

/-! ## The adversary of the array -/

/-- The layout after `i` operations, if the reports are `r`. -/
def layAt (G0 : GapSt) (adv : List ℕ → Edit) (r : List ℕ) : ℕ → GapSt
  | 0 => G0
  | i+1 => (editG (layAt G0 adv r i) (adv (r.take i))).val.1

/-- The operations of the array, for the reports `r`. -/
def advL (G0 : GapSt) (adv : List ℕ → Edit) (r : List ℕ) : List (ℕ × Option ℤ) := (editG (layAt G0 adv r r.length) (adv r)).val.2.map up

/-- A list of cells as an array with positions from 1. -/
def arrOf (a : List (Option ℤ)) : Arr := fun h => if h = 0 then none else a[h-1]?.join

end RangeLIS.PaperText.Cube.GapList
