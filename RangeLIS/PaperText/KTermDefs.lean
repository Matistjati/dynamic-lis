import RangeLIS.PaperText.KNameOps
import RangeLIS.PaperText.JCell
import RangeLIS.BelowHalf.PieceGeoSpec

/-!
# The small piece of the text: when the live maxima of an input are right, and the contracts

Definitions and statements only.

* `CellAtT`, `LayerAtT`, **`TermAtT`**: the live maxima of the input `i` in a term are right for the weights `b` and the points `Z`.
* **`TermGoodT`**: the contract of one input in one term.  Good rectangles (`Sured`) are needed only where a value is read or a gain is told: "If the rectangle is not good, this rule still returns an interval or the empty set."
* **`NamesGoodT`**: the contract of one input in the whole piece: (a), (c), (d), (e) of `lem:piece`.

These are `CellAt`, …, `NamesGood` of the library word by word, with the programs of the text.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Ord (PMat IsProd)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price)

variable {σs σl : Type}

/-! ### One input in one term -/

/-- The live maximum has the rows `R` that have a column, the weights `b`, the scores `M` and the maxima `G`.  `Q` bounds one reading of an initial function. -/
def CellAtT (X : Ctx) (n Q : ℕ) (ad : ℤ → ℤ) (R : ℤ → Prop) (M : PMat) (b G : ℤ → ℤ) (C : CellT) : Prop :=
  (∀ z, R z ∧ (∃ x, M.ok z x) ↔ C.s.lo ≤ z ∧ z ≤ C.s.hi) ∧ C.Ok X n Q ad M.val b G

variable (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (W : Inputs) (t : Term)

/-- Both live maxima of a layer.  "Its maxima [of the first] are the weights of the second". -/
def LayerAtT (G₀ : TermGeo σs σl) (Q : ℕ) (Z : List Point) (i : ℤ) (b : ℤ → ℤ) (k : ℕ) (L : LayerSt) (C : CellT × CellT) (U V : ℤ → ℤ) : Prop :=
  CellAtT (ctxA K q I t G₀ k L) q.n Q (upOf L.ps) ((W.on q t).ok i) (q.matA Z t L.ps) b U C.1 ∧
    CellAtT (ctxB K q I t G₀ k L) q.n Q (fun p => max t.v (mark L.ps p).2) (reach q W t Z L.ps i) (q.matB Z t L.ps) U V C.2

/-- **The live maxima of the input `i` in the term are right** for the points `Z` and the weights `b`. -/
def TermAtT (Q : ℕ) (Z : List Point) (i : ℤ) (b : ℤ → ℤ) (B : Birth σs σl) (N : TermVerT) : Prop :=
  match B.1, N with
  | .short T, .short C => ∃ V, CellAtT (ctxS K q I t B.2 T) q.n Q (max t.v) ((W.on q t).ok i) (q.matS Z t) b V C
  | .high Ls, .high Cs => ∀ k L, Ls.getD k none = some L → match Cs.getD k none with
    | some C => ∃ U V, LayerAtT K q I W t B.2 Q Z i b k L C U V
    | none => NoWay q W t Z L.ps i
  | _, _ => False

/-- **The contract of an input in a term.**  `Q` belongs to the live maxima.  The price of everything is `P.unit n κ` for each layer, and once more for each pair of layers (the vote: "This takes `O(Q²+1)` time"). -/
def TermGoodT (Q P : Price) : Prop := ∀ (σs σl : Type) (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (W : Inputs) (t : Term) (κ₀ κ : ℕ) (Z₀ : List Point) (Ms : List (List Point))
    (B : Birth σs σl), q.x₀ ≤ q.x₁ → q.Takes t → Ms.length = q.ws.length → (t.kind = .high ↔ ∃ Ls, B.1 = .high Ls) → Fixed K q I W t κ₀ κ Z₀ Ms B →
  ∀ i, q.n0 ≤ i → i ≤ q.n1 → W.lo i ≤ t.h → let u := q.unit P κ; let Q := Q.unit q.n κ; let S := t.shape (W.lo i)
  (∀ c, let r := makeTermT K q I t B i c
    r.cost ≤ u ∧ ∃ N, r.val = some N ∧ TermAtT K q I W t Q Z₀ i (fun z => W.F i z - c) B N) ∧
  ∀ (Z : List Point) (b : ℤ → ℤ) (N : TermVerT) (G : TermGeo σs σl), Sorted Z → TermAtT K q I W t Q Z i b B N → Eyes K q t κ Z B.1 G →
    (∀ V x, Sured q t Z Ms → Meet.Top S b (q.H Z) V → S.Col x → let r := askTermT K q I t B G N x
      r.cost ≤ u ∧ ∃ l g, r.val = some (V x, l, g) ∧ IsLeast {z | Wins S b (q.H Z) V z x} l ∧ IsGreatest {z | Wins S b (q.H Z) V z x} g) ∧
    (∀ up c d, let r := weightTermT K q I t B G N up c d
      r.cost ≤ u ∧ TermAtT K q I W t Q Z i (shifted up c d b) B r.val) ∧
    ∀ (up : Bool) (Z' : List Point) (G' : TermGeo σs σl) (D : TermEdit), Sorted Z' → Eyes K q t κ Z' B.1 G' → TermTick q t κ up Z Z' B.1 D →
      let r := repairT K q I t B G G' N up D
      r.cost ≤ u ∧ TermAtT K q I W t Q Z' i b B r.val.1 ∧ ∀ V V', Sured q t Z Ms → Sured q t Z' Ms → Meet.Top S b (q.H Z) V → Meet.Top S b (q.H Z') V' →
        (r.val.2.1 ≤ r.val.2.2 → S.Col r.val.2.1 ∧ S.Col r.val.2.2) ∧ ∀ x, S.Col x → V' x = bent up r.val.2 V x

/-- **The contract of one input in the piece.**  `V` is chosen by the proof: the version `v` of the input `i` is right for the function `β` and the points `Z`. -/
def NamesGoodT (K : Piece.Inner σs σl) (V : Setup → ℕ → Inst σs σl → ℤ → (ℤ → ℤ) → List Point → NameT → Prop) (P : Price) : Prop :=
  ∀ (A : Setup) (κ : ℕ) (s : Inst σs σl), A.Good → A.κ ≤ κ → Laidout K A κ s → let q := A.q; let I := A.I; let W := A.W; let u := q.unit P κ
    ∀ i, q.n0 ≤ i → i ≤ q.n1 →
      (let r := nameT q I s i; V A κ s i (W.F i) A.Z₀ r.val ∧ r.cost ≤ u) ∧
      ∀ (Z : List Point) (g : Geo σs σl) (β : ℤ → ℤ) (v : NameT), q.Holds Z → Shows K A κ s g Z → V A κ s i β Z v → Covered q A.Z₀ Z →
        (∀ j, W.lo i ≤ j → j ≤ q.b → let r := askT K q I s g v j
          (q.Out Z (W.lo i) β j r.val.1 ∧ IsLeast {t | q.Wins Z (W.lo i) β j t} r.val.2.1 ∧ IsGreatest {t | q.Wins Z (W.lo i) β j t} r.val.2.2) ∧ r.cost ≤ u) ∧
        (∀ up c d, let r := shiftT K q I s g v up c d
          (V A κ s i (shifted up c d β) Z r.val.1 ∧ q.Moves (W.lo i) up Z Z β (shifted up c d β) r.val.2) ∧ r.cost ≤ u) ∧
        ∀ (t : Ticket σs σl) (up : Bool) (Z' : List Point), Brings K A κ s t up Z Z' → Covered q A.Z₀ Z' → let r := ticketT K q I s t v
          (V A κ s i β Z' r.val.1 ∧ q.Moves (W.lo i) up Z Z' β β r.val.2) ∧ r.cost ≤ u

end RangeLIS.PaperText.Below
