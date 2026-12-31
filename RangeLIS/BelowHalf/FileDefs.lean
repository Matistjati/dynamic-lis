module

public import RangeLIS.BelowHalf.Grid
public import RangeLIS.GapDefs

/-!
# Range LIS with both operations below `√n`, part 2: the sorted file, counted (definitions only)

Statements: `FileStep.lean` (one assignment), `FileRun.lean` (runs), with `FilePhases.lean` and `FileOrder.lean` for
the parts of one assignment.

The indices of the array lie in the order of their keys `(A[p], −p)` in slots with gaps between them. The slots and how
elements are spread over them are those of `RangeLIS/GapDefs.lean`, used unchanged; its list elements are here the indices, as integers.
Beside that tree the file has two arrays: `own` says what each slot holds, `keys` has the values by index.

**An assignment** `A[p] := v` (`assignS`) takes the index `p` out of the file and puts it in again at its new place. Each time the place is
found by binary search over the ranks (`rankS`): a probe walks down the tree to the slot of that rank, reads there which index it is,
and compares the keys. The tree returns the slots it has rewritten. `rewriteS` compares them with `own` and makes phases of the slots that differ:
**first all that are cleared, then all that are filled**.

**The mirror** is an array of slots for the user of the phases, who changes it phase by phase (`mirS`); it is behind the file until all
phases of an assignment are done. `pointsS` lists its points in the order of the columns.

The number of elements is at most `n`, the length of the array; the sizes of the slots are computed from `n` (`gapStart`).
Every function returns its steps (`RangeLIS/CostModel.lean`). Values are only compared and copied.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps Gap WaveLIS

/-- The sorted file. -/
structure File where
  gap : GapSt
  own : Array (Option ℕ)
  keys : Array ℤ

/-! ### The place of a key -/

/-- Is the key of the element with number `m` of the file at least the key `(v, −p)`? -/
def probeS (F : File) (v : ℤ) (p m : ℕ) : Steps Bool := do
  tick
  let k ← findLay F.gap.s F.gap.w 0 m F.gap.lay
  let q := (F.own.getD k none).getD 0
  let u := F.keys.getD q 0
  return decide (v < u ∨ (v = u ∧ q ≤ p))

/-- How many elements of the file have a key below `(v, −p)`. -/
def rankS (F : File) (v : ℤ) (p : ℕ) : Steps ℕ := do
  tick
  TreeAlg.searchS (probeS F v p) 0 F.gap.lay.cnt

/-! ### From rewritten slots to phases -/

/-- What a cell of the tree over the slots stands for. -/
def decode (c : Option ℤ) : Option ℕ := c.map Int.toNat

/-- The slots that lose their index, in front of `acc`. -/
def clearsS (own : Array (Option ℕ)) : Moves → List Phase → Steps (List Phase)
  | [], acc => do tick; return acc
  | m :: ws, acc => do
    tick
    let r ← clearsS own ws acc
    return match own.getD m.1 none, decode m.2 with
      | none, _ => r
      | some q, none => ⟨m.1, q, false⟩ :: r
      | some q, some q' => if q = q' then r else ⟨m.1, q, false⟩ :: r

/-- The slots that get an index that they did not have, in front of `acc`. -/
def fillsS (own : Array (Option ℕ)) : Moves → List Phase → Steps (List Phase)
  | [], acc => do tick; return acc
  | m :: ws, acc => do
    tick
    let r ← fillsS own ws acc
    return match decode m.2, own.getD m.1 none with
      | none, _ => r
      | some q, none => ⟨m.1, q, true⟩ :: r
      | some q, some q' => if q = q' then r else ⟨m.1, q, true⟩ :: r

/-- Write the rewritten slots into the array. -/
def ownS : Array (Option ℕ) → Moves → Steps (Array (Option ℕ))
  | a, [] => do tick; return a
  | a, m :: ws => do
    tick
    let a' ← writeA a m.1 (decode m.2)
    ownS a' ws

/-- One insertion or deletion in the tree: the new file, and its phases. -/
def rewriteS (F : File) (o : SqrtIndel.Op) : Steps (File × List Phase) := do
  tick
  let R ← gapStep F.gap o
  let B ← fillsS F.own R.2 []
  let C ← clearsS F.own R.2 B
  let a ← ownS F.own R.2
  return (⟨R.1, a, F.keys⟩, C)

/-! ### An assignment -/

/-- **`A[p] := v`**: the new file, and the phases in their order. -/
def assignS (F : File) (p : ℕ) (v : ℤ) : Steps (File × List Phase) := do
  tick
  let k ← rankS F (F.keys.getD p 0) p
  let D ← rewriteS F (.del k)
  let ks ← writeA D.1.keys p v
  let k' ← rankS ⟨D.1.gap, D.1.own, ks⟩ v p
  let I ← rewriteS ⟨D.1.gap, D.1.own, ks⟩ (.ins k' p)
  let zs ← appendL D.2 I.2
  return (I.1, zs)

/-! ### Preprocessing -/

/-- The points `(p, A[p])` of the array, the first index being `p`. -/
def pairS : ℕ → List ℤ → Steps (List Pt)
  | _, [] => do tick; return []
  | p, v :: A => do
    tick
    let r ← pairS (p + 1) A
    return (p, v) :: r

/-- **The file of an array.** -/
def buildS (A : List ℤ) : Steps File := do
  tick
  let ks ← toArrayL A
  let ps ← pairS 0 A
  let S ← ofPair (msort keyLe ks.size ps)
  let cs ← mapL (fun q : Pt => (q.1 : ℤ)) S
  let G ← gapStart ks.size cs
  let cells ← cellsLay G.s G.lay []
  let os ← mapL decode cells
  let own ← toArrayL os
  return ⟨G, own, ks⟩

/-! ### The mirror -/

/-- One phase in the mirror. -/
def mirS (M : Array (Option ℕ)) (z : Phase) : Steps (Array (Option ℕ)) :=
  writeA M z.slot (if z.fill then some z.idx else none)

/-- The points in the first `k` slots, in front of `acc`. -/
def pointsS (M : Array (Option ℕ)) : ℕ → List Point → Steps (List Point)
  | 0, acc => do tick; return acc
  | k + 1, acc => do
    tick
    match M.getD k none with
    | none => pointsS M k acc
    | some p => pointsS M k ((2 * (k : ℤ) + 2, 2 * (p : ℤ) + 2) :: acc)

/-! ### Runs, and what is measured -/

/-- The slots of the file. -/
def File.slots (F : File) : Slots := F.own.toList

/-- The file after the assignments `as` (index, value). -/
def fileRun (F : File) (as : List (ℕ × ℤ)) : File := as.foldl (fun F a => (assignS F a.1 a.2).val.1) F

/-- All phases of the assignments `as`, in order. -/
def filePhases : File → List (ℕ × ℤ) → List Phase
  | _, [] => []
  | F, a :: as => (assignS F a.1 a.2).val.2 ++ filePhases (assignS F a.1 a.2).val.1 as

/-- The steps of the assignments `as` together. -/
def fileCost : File → List (ℕ × ℤ) → ℕ
  | _, [] => 0
  | F, a :: as => (assignS F a.1 a.2).cost + fileCost (assignS F a.1 a.2).val.1 as

/-- The array after the assignments `as`. -/
def arrayRun (A : List ℤ) (as : List (ℕ × ℤ)) : List ℤ := as.foldl (fun A a => A.set a.1 a.2) A

/-- The cells of the file: the tree over the slots, and the two arrays. -/
def File.cells (F : File) : ℕ := F.gap.lay.cells + F.own.size + F.keys.size

end RangeLIS.BelowHalf
