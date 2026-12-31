import RangeLIS.PaperText.JSpec

/-!
# One live maximum of one input (a section of an earlier version of the text, "For one input"): the programs start, read, shift, change, and their contract

Definitions and statements only; the proof is `cellGoodT` (`JCell.lean`).  This is `Piece.Cell` with the live maximum of the text (`LiveT`) in place of the library's; `CellGoodT` is `Piece.CellGood` word by word with the new programs.

| Operation | Program | Text |
|---|---|---|
| start | `cellStartT X i c` | *Start* of a section of an earlier version of the text; the input `i` with `c = ω_i(s∘)` subtracted from its weights; `none`: it has no row with a column |
| read at `z` | `CellT.askT` | the maximum, the least and the greatest best row |
| shift | `CellT.weightT up v w` | `Change`: `±1` on the weights of the rows `v … w`; returns `J` |
| change by a patch | `CellT.matrixT up D` | `Change` for the patch with the ends `D` (`lem:ends`), restricted to the rows and columns of the input; returns `J` |

Every operation costs `P.unit n κ` steps, `κ` for one reading of a weight, a score or an end of a row, or a question to the selector.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open RangeLIS.BelowHalf.Ord (PMat)
open RangeLIS.BelowHalf.Sel (Seed)
open RangeLIS.BelowHalf.Piece (Ctx MaskReads bent shifted)
open DynLIS.CubeOuter (Price)

/-- The live maximum of one input: which input and which rows (`s`), its first column, and the version. -/
structure CellT where
  s : Seed
  x0 : ℤ
  R : LiveT

/-- **Start**: the input `i`, with `c` subtracted from all weights; `none` if it has no row with a column.  Rows without a column and columns before the first row are left out here. -/
def cellStartT (X : Ctx) (i c : ℤ) : Steps (Option CellT) := do
  let o ← Seed.make X.S X.B i c
  match o with
  | none => return none
  | some s => do
    let x0 ← X.S.adm s.lo
    let R ← liveStartT (X.base s x0)
    return some ⟨s, x0, R⟩

namespace CellT

variable (X : Ctx) (m m' : ℤ → ℤ → Steps ℤ) (C : CellT)

/-- The maximum at `z`, the least and the greatest best row.  `m` reads the present scores. -/
def askT (z : ℤ) : Steps (ℤ × ℤ × ℤ) := readT (X.base C.s C.x0) m C.R z

/-- The weights of the rows `v … w` change by one. -/
def weightT (up : Bool) (v w : ℤ) : Steps (CellT × (ℤ × ℤ)) := do
  let r ← changeT (X.base C.s C.x0) m m C.R (Dual.Event.weight (X.base C.s C.x0) up v w)
  return (⟨C.s, C.x0, r.1⟩, r.2)

/-- A patch: from the scores `m` to `m'`; `D` has the ends of its rows and columns, for all inputs. -/
def matrixT (up : Bool) (D : Mask) : Steps (CellT × (ℤ × ℤ)) := do
  let c ← Dual.Event.clip (X.base C.s C.x0) D
  let r ← changeT (X.base C.s C.x0) m m' C.R (Dual.Event.matrix up D c.1 c.2)
  return (⟨C.s, C.x0, r.1⟩, r.2)

/-- The rows and columns of the input. -/
def shape (ad : ℤ → ℤ) : Shape := C.s.shape X.B ad

/-- **The version is right** for the weights `b`, the scores `M` and the maxima `G`.  `K` bounds one reading of an initial function. -/
def Ok (n K : ℕ) (ad : ℤ → ℤ) (M : Mat) (b G : ℤ → ℤ) : Prop :=
  ∃ (M₀ : Mat) (b₀ G₀ g₀ u₀ : ℤ → ℤ), (X.base C.s C.x0).Good K (C.shape X ad) M₀ b₀ G₀ g₀ u₀ ∧
    IsT (X.base C.s C.x0) (C.shape X ad) G₀ g₀ u₀ C.R M b G ∧ C.s.hi - C.s.lo ≤ n ∧ X.B.x1 - C.x0 ≤ n

/-- The pairs of a patch in the rows and columns of the input. -/
def cut (A : ℤ → ℤ → Prop) : ℤ → ℤ → Prop := fun s z => A s z ∧ (C.s.lo ≤ s ∧ s ≤ C.s.hi) ∧ C.x0 ≤ z ∧ z ≤ X.B.x1

/-- What a change returns: the new version, whose maxima differ by one exactly on `J`, and `J` in the range of the columns. -/
def Moves (n K : ℕ) (ad : ℤ → ℤ) (r : Steps (CellT × (ℤ × ℤ))) (M' : Mat) (b' G : ℤ → ℤ) (up : Bool) (u : ℕ) : Prop :=
  (r.val.1.s = C.s ∧ r.val.1.x0 = C.x0) ∧ r.val.1.Ok X n K ad M' b' (bent up r.val.2 G) ∧ (r.val.2.1 ≤ r.val.2.2 → C.x0 ≤ r.val.2.1 ∧ r.val.2.2 ≤ X.B.x1) ∧ r.cost ≤ u

end CellT

/-- **The contract of a live maximum of one input**, with the prices: `Q.unit n κ` bounds one reading of an initial function, `P.unit n κ` each of start, read, shift and change. -/
def CellGoodT (Q P : Price) : Prop := ∀ (n κ₀ κ : ℕ) (X : Ctx) (F M : PMat) (lo ad : ℤ → ℤ), X.Good n κ₀ κ F M lo ad →
  (-n ≤ X.B.s0 ∧ X.B.s1 ≤ n) → (-n ≤ ad X.B.s0 ∧ X.B.x1 ≤ n) → let K := Q.unit n κ; let u := P.unit n κ
  (∀ i c, X.B.n0 ≤ i → i ≤ X.B.n1 → let r := cellStartT X i c
    r.cost ≤ u ∧ match r.val with
      | none => ∀ z x, ¬ (F.ok i z ∧ M.ok z x)
      | some C => (∀ z, F.ok i z ∧ (∃ x, M.ok z x) ↔ C.s.lo ≤ z ∧ z ≤ C.s.hi) ∧ ∃ G, C.Ok X n K ad M.val (fun z => F.val i z - c) G) ∧
  ∀ (C : CellT) (m : ℤ → ℤ → Steps ℤ) (N : Mat) (b G : ℤ → ℤ), C.Ok X n K ad N b G → (X.B.s0 ≤ C.s.lo ∧ C.s.hi ≤ X.B.s1) → Dual.ReadsMat m κ (C.shape X ad) N →
    (∀ x, (C.shape X ad).Col x → let r := C.askT X m x
      (r.val.1 = G x ∧ IsLeast {z | Wins (C.shape X ad) b N G z x} r.val.2.1 ∧ IsGreatest {z | Wins (C.shape X ad) b N G z x} r.val.2.2) ∧ r.cost ≤ u) ∧
    (∀ up v w, C.Moves X n K ad (C.weightT X m up v w) N (shifted up v w b) G up u) ∧
    ∀ (up : Bool) (D : Mask) (N' : Mat) (m' : ℤ → ℤ → Steps ℤ) (A : ℤ → ℤ → Prop), Dual.ReadsMat m' κ (C.shape X ad) N' → Rising (C.shape X ad) N' → MaskReads n κ D A →
      (if up then Edit (C.shape X ad) N N' (C.cut X A) else Edit (C.shape X ad) N' N (C.cut X A)) → C.Moves X n K ad (C.matrixT X m m' up D) N' b G up u

end RangeLIS.PaperText.Below
