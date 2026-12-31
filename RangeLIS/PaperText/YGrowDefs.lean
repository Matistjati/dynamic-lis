import RangeLIS.PaperText.YGapListCost
import RangeLIS.PaperText.XGrowDefs

/-!
# The whole array for lists of any length: the program

The structures of `thm_cube_list` and `thm_space_list` are for lists of at most `N` places. Here is a program for lists without a greatest length, with at most `n` places at the start. It builds the structure again from time to time.

**The program.** Let `ℓ = max(n, m)` for the number `m` of places at the start. We build the structure for `2ℓ` places. After `⌊ℓ/2⌋ + 1` insertions and deletions we read the list from the layout (`XGap.listG`), and build anew, with the `ℓ` of this moment (`turnS`). The operation that builds has its report from the old structure.

**The random bits** are a stream (`Bits`): each build reads the next ones. The stream stands for a source of random bits; it is not stored. Reading a bit is counted in `Fam.start`.

`Fam` is what is used of the structures: for each `N` the preprocessing, with the layout (`XGapLayDefs.lean`), and the program for a single assignment to a cell, which reports a length. `editS` (`YGapListDefs.lean`) makes of it one operation on a list.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.GrowList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit listG)

/-- A stream of random bits. -/
abbrev Bits : Type := ℕ → Fin 2

/-- `m` random bits as a stream. After them come zeros; the theorems ask for so many bits that no build reads one of these. -/
def stream {m : ℕ} (ω : Fin m → Fin 2) : Bits := fun i => if h : i < m then ω ⟨i, h⟩ else 0

/-- **Structures for lists of at most `N` places**, for each `N`: `Mem N` is what preprocessing makes and what stays as it is (the random numbers), `St N` the states of the structure for `slotN N` cells, `need N` the number of random bits. -/
structure Fam where
  Mem : ℕ → Type
  St : ℕ → Type
  need : ℕ → ℕ
  start : (N : ℕ) → (Fin (need N) → Fin 2) → List (Option ℤ) → Steps (Mem N × GapSt × St N)
  step : (N : ℕ) → Mem N → ℕ × ℤ → St N → Steps (St N × ℕ)

variable (F : Fam) (U n : ℕ)

/-- The state: `ℓ`; how many insertions and deletions there are until one builds; the structure for `2ℓ` places; the random bits that were not read yet. -/
structure GrowSt where
  size : ℕ
  left : ℕ
  mem : F.Mem (2 * size)
  lay : GapSt
  st : F.St (2 * size)
  rest : Bits

/-- **A build** for the list `xs`, with the next random bits. -/
def buildS (w : Bits) (xs : List (Option ℤ)) : Steps (GrowSt F) := do
  tick
  let m ← lenL xs
  let S ← F.start (2 * max n m) (fun i => w i) xs
  return ⟨max n m, max n m / 2, S.1, S.2.1, S.2.2, fun i => w (i + F.need (2 * max n m))⟩

/-- **What comes after an operation**: count it, or build. `s` is the structure after the operation. -/
def turnS (e : Edit) (σ : GrowSt F) (s : GapSt × F.St (2 * σ.size)) : Steps (GrowSt F) :=
  match e.moves, σ.left with
  | false, j => return ⟨σ.size, j, σ.mem, s.1, s.2, σ.rest⟩
  | true, j+1 => return ⟨σ.size, j, σ.mem, s.1, s.2, σ.rest⟩
  | true, 0 => do
    let xs ← listG s.1
    buildS F n σ.rest xs

/-- **One operation with its report.** -/
def growS (e : Edit) (σ : GrowSt F) : Steps (GrowSt F × ℕ) := do
  tick
  let s ← GapList.editS U (F.step (2 * σ.size) σ.mem) e (σ.lay, σ.st)
  let τ ← turnS F n e σ s.1
  return (τ, s.2)

/-- **The run**: the state and the list of the reports after `i` operations. -/
def runG (σ0 : GrowSt F) (adv : List ℕ → Edit) : ℕ → Steps (GrowSt F × List ℕ)
  | 0 => return (σ0, [])
  | i+1 => do
    let r ← runG σ0 adv i
    let s ← growS F U n (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

/-! ## What the theorems speak of -/

/-- The list after `i` operations, if the reports are `r`, without a greatest length (`XGap.Edit.free`). -/
def freeAt (xs : List (Option ℤ)) (adv : List ℕ → Edit) (r : List ℕ) : ℕ → List (Option ℤ)
  | 0 => xs
  | i+1 => (adv (r.take i)).free (freeAt xs adv r i)

section
variable (σ0 : GrowSt F) (xs : List (Option ℤ)) (adv : List ℕ → Edit) (i : ℕ)

/-- The state after `i` operations. -/
def gst : GrowSt F := (runG F U n σ0 adv i).val.1

/-- The reports of the first `i` operations. -/
def grp : List ℕ := (runG F U n σ0 adv i).val.2

/-- The operation number `i`, from 0. -/
def ged : Edit := adv (grp F U n σ0 adv i)

/-- Its time. -/
def gct : ℕ := (growS F U n (ged F U n σ0 adv i) (gst F U n σ0 adv i)).cost

/-- The time of its build; 0 if it does not build. -/
def gtn : ℕ := (turnS F n (ged F U n σ0 adv i) (gst F U n σ0 adv i)
  (GapList.editS U (F.step (2 * (gst F U n σ0 adv i).size) (gst F U n σ0 adv i).mem) (ged F U n σ0 adv i) ((gst F U n σ0 adv i).lay, (gst F U n σ0 adv i).st)).val.1).cost

/-- The list before it. -/
def gls : List (Option ℤ) := freeAt xs adv (grp F U n σ0 adv i) i
end

end RangeLIS.PaperText.Cube.GrowList
