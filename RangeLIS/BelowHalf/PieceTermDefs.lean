module

public import RangeLIS.BelowHalf.PieceVote
public import RangeLIS.BelowHalf.PieceCell
public import RangeLIS.BelowHalf.TieGrid
public import RangeLIS.BelowHalf.TieVote

/-!
# Part 7: one term, the statements

Between the cells (`PieceCell.lean`) and the names (`PieceName*.lean`). Nothing here knows how a selector or an index works.

* `Spot.matS`, `matA`, `matB`: the scores of a term for the points `Z`: sites to terminals; sites to the marks of a layer; marks to terminals.
* `Fixed`: what the installation leaves for the term is right. `Eyes`: the present indices read the scores of the points `Z`. `TermTick`: the masks of a ticket are those of the
  change from `Z` to `Z'`; in a layer one leg changes and the other does not.
* `Term.shape`: the sites and terminals of the term for a name whose first site is `lo`. `TermAt`: the state of the name in the term is right for the weights `b`.
* **`TermGood`**: the contract. The certificate is needed only where a value is read or the changed outputs are told, not to keep the state right.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Ord (PMat IsProd)
open Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3 (first)

variable {σs σl : Type}

/-! ### Matrices -/

/-- Mark number `p`. -/
def mark (ps : Array Point) (p : ℤ) : Point := ps.getD p.toNat (0, 0)

/-- The first mark at the height `z` or above; `ps.size` if there is none. -/
def upOf (ps : Array Point) (z : ℤ) : ℤ := (first 0 ((ps.size : ℤ) - 1) fun p => return decide (z ≤ (mark ps p).2)).val

namespace Spot

variable (q : Spot) (Z : List Point) (t : Term) (ps : Array Point)

/-- Sites to terminals. -/
def matS : PMat := Store.part Z q.x₀ q.x₁ t.l t.h t.v t.w

/-- Sites to marks. -/
def matA : PMat := legA Z q.x₀ t.l t.h 0 ((ps.size : ℤ) - 1) (mark ps)

/-- Marks to terminals. -/
def matB : PMat := legB Z q.x₁ 0 ((ps.size : ℤ) - 1) t.v t.w (mark ps)

end Spot

/-- The names with their weights at the installation, for the sites of a term. -/
def Inputs.on (W : Inputs) (q : Spot) (t : Term) : PMat :=
  ⟨fun i z => (q.n0 ≤ i ∧ i ≤ q.n1) ∧ (t.l ≤ z ∧ z ≤ t.h) ∧ W.lo i ≤ z, W.F⟩

/-- The numbers of a term. -/
structure Spot.Takes (q : Spot) (t : Term) : Prop where
  low : 0 ≤ t.l
  site : t.l ≤ t.h
  left : t.l ≤ t.v
  mark : t.v ≤ t.w
  right : t.h ≤ t.w
  top : t.w ≤ q.n

/-- The sites and terminals of a term for a name with the first site `lo`. -/
def _root_.RangeLIS.BelowHalf.Term.shape (t : Term) (lo : ℤ) : Shape := ⟨max lo t.l, t.h + 1, t.w + 1, max t.v⟩

/-! ### The installation -/

variable (K : Inner σs σl) (q : Spot) (I : Ink) (W : Inputs) (t : Term)

/-- One layer. `κ₀` bounds one reading, `κ` one question to a selector. -/
structure LayerFixed (G : TermGeo σs σl) (κ₀ κ : ℕ) (Z₀ : List Point) (k : ℕ) (L : LayerSt) : Prop where
  size : 0 < L.ps.size ∧ L.ps.size ≤ q.n
  marks : Marks q.x₀ q.x₁ 0 ((L.ps.size : ℤ) - 1) (mark L.ps)
  up : 0 ≤ upOf L.ps t.l
  one : (ctxA K q I t G k L).Good q.n κ₀ κ (W.on q t) (q.matA Z₀ t L.ps) W.lo (upOf L.ps)
  two : ∃ (C : PMat) (lo : ℤ → ℤ), IsProd (W.on q t) (q.matA Z₀ t L.ps) C ∧
    (ctxB K q I t G k L).Good q.n κ₀ κ C (q.matB Z₀ t L.ps) lo fun p => max t.v (mark L.ps p).2

/-- One term; `Ms` are its layers. -/
def Fixed (κ₀ κ : ℕ) (Z₀ : List Point) (Ms : List (List Point)) (B : Birth σs σl) : Prop :=
  match B.1 with
  | .short T => t.kind ≠ .high ∧ (ctxS K q I t B.2 T).Good q.n κ₀ κ (W.on q t) (q.matS Z₀ t) W.lo (max t.v)
  | .high Ls => Ls.size = Ms.length ∧ ∀ k, match Ls.getD k none with
    | none => Ms.getD k [] = []
    | some L => L.ps.toList = Ms.getD k [] ∧ LayerFixed K q I W t B.2 κ₀ κ Z₀ k L

/-! ### The present indices, and a ticket -/

/-- The indices `G` read the scores of the points `Z`. -/
def Eyes (κ : ℕ) (Z : List Point) (B : TermSt) (G : TermGeo σs σl) : Prop :=
  match B with
  | .short _ => MatReads (G.eyeS K q) κ (q.matS Z t)
  | .high Ls => ∀ k L, Ls.getD k none = some L → MatReads (G.eyeA K q k) κ (q.matA Z t L.ps) ∧ MatReads (G.eyeB K q k) κ (q.matB Z t L.ps)

/-- `M'` is `M` with one more in the entries of `A`, which is a mask. -/
structure Ups (M M' : PMat) (A : ℤ → ℤ → Prop) : Prop where
  ok : ∀ z x, A z x → M.ok z x
  box : Ord.Box A
  gain : ∀ z x, A z x → M'.val z x = M.val z x + 1
  same : ∀ z x, M.ok z x → ¬ A z x → M'.val z x = M.val z x

/-- The matrix goes from `M` to `M'`, one up or one down in the entries of the mask `D`. -/
def Turn (κ : ℕ) (up : Bool) (D : Mask) (M M' : PMat) : Prop := ∃ A, MaskReads q.n κ D A ∧ if up then Ups M M' A else Ups M' M A

/-- Nothing changes. -/
def Rests (M M' : PMat) : Prop := ∀ z x, M.ok z x → M'.val z x = M.val z x

def LegTick (κ : ℕ) (up : Bool) (Z Z' : List Point) (ps : Array Point) : LegEdit → Prop
  | .one D => Turn q κ up D (q.matA Z t ps) (q.matA Z' t ps) ∧ Rests (q.matB Z t ps) (q.matB Z' t ps)
  | .two D => Turn q κ up D (q.matB Z t ps) (q.matB Z' t ps) ∧ Rests (q.matA Z t ps) (q.matA Z' t ps)

/-- One up or one down in the entries of a mask, without readers. -/
def Step (up : Bool) (M M' : PMat) : Prop := ∃ A, if up then Ups M M' A else Ups M' M A

/-- The masks of the ticket. That the scores of the whole term go one up or down is said as well; for a high term it does not follow from its layers. -/
def TermTick (κ : ℕ) (up : Bool) (Z Z' : List Point) (B : TermSt) (D : TermEdit) : Prop := Step up (q.matS Z t) (q.matS Z' t) ∧ match B, D with
  | .short _, .short D => Turn q κ up D (q.matS Z t) (q.matS Z' t)
  | .high Ls, .high Ds => ∀ k L, Ls.getD k none = some L → ∃ E, Ds.getD k none = some E ∧ LegTick q t κ up Z Z' L.ps E
  | _, _ => False

/-! ### One name in the term -/

/-- The cell has the rows `R` that have an argument, the weights `b`, the matrix `M` and the maxima `G`. `Q` bounds one reading of an initial function. -/
def CellAt (X : Ctx) (n Q : ℕ) (ad : ℤ → ℤ) (R : ℤ → Prop) (M : PMat) (b G : ℤ → ℤ) (C : Cell) : Prop :=
  (∀ z, R z ∧ (∃ x, M.ok z x) ↔ C.s.lo ≤ z ∧ z ≤ C.s.hi) ∧ C.Ok X n Q ad M.val b G

/-- The marks that the name `i` can use. -/
def reach (Z : List Point) (ps : Array Point) (i p : ℤ) : Prop := ∃ z, (W.on q t).ok i z ∧ (q.matA Z t ps).ok z p

/-- Both cells of a layer. The weights of the marks are the maxima of the first cell. -/
def LayerAt (G₀ : TermGeo σs σl) (Q : ℕ) (Z : List Point) (i : ℤ) (b : ℤ → ℤ) (k : ℕ) (L : LayerSt) (C : Cell × Cell) (U V : ℤ → ℤ) : Prop :=
  CellAt (ctxA K q I t G₀ k L) q.n Q (upOf L.ps) ((W.on q t).ok i) (q.matA Z t L.ps) b U C.1 ∧
    CellAt (ctxB K q I t G₀ k L) q.n Q (fun p => max t.v (mark L.ps p).2) (reach q W t Z L.ps i) (q.matB Z t L.ps) U V C.2

/-- No site of the name has a way through a mark of the layer. -/
def NoWay (Z : List Point) (ps : Array Point) (i : ℤ) : Prop := ∀ z p x, ¬ ((W.on q t).ok i z ∧ (q.matA Z t ps).ok z p ∧ (q.matB Z t ps).ok p x)

/-- **The state of the name `i` is right** for the points `Z` and the weights `b`. -/
def TermAt (Q : ℕ) (Z : List Point) (i : ℤ) (b : ℤ → ℤ) (B : Birth σs σl) (N : TermName) : Prop :=
  match B.1, N with
  | .short T, .short C => ∃ V, CellAt (ctxS K q I t B.2 T) q.n Q (max t.v) ((W.on q t).ok i) (q.matS Z t) b V C
  | .high Ls, .high Cs => ∀ k L, Ls.getD k none = some L → match Cs.getD k none with
    | some C => ∃ U V, LayerAt K q I W t B.2 Q Z i b k L C U V
    | none => NoWay q W t Z L.ps i
  | _, _ => False

/-! ### The contract -/

/-- The certificate, if the term needs one. -/
def Sured (Z : List Point) (Ms : List (List Point)) : Prop := t.kind = .high → Cert Z q.x₀ q.x₁ t Ms

/-- The scores between the borders of the piece. -/
def Spot.H (q : Spot) (Z : List Point) : Mat := strip Z q.x₀ q.x₁

/-- **The contract of a term.** `Q` belongs to the cells. The price of everything is `P.unit n κ` for each layer, and once more for each pair of layers. -/
def TermGood (Q P : Price) : Prop := ∀ (σs σl : Type) (K : Inner σs σl) (q : Spot) (I : Ink) (W : Inputs) (t : Term) (κ₀ κ : ℕ) (Z₀ : List Point) (Ms : List (List Point))
    (B : Birth σs σl), q.x₀ ≤ q.x₁ → q.Takes t → Ms.length = q.ws.length → (t.kind = .high ↔ ∃ Ls, B.1 = .high Ls) → Fixed K q I W t κ₀ κ Z₀ Ms B →
  ∀ i, q.n0 ≤ i → i ≤ q.n1 → W.lo i ≤ t.h → let u := q.unit P κ; let Q := Q.unit q.n κ; let S := t.shape (W.lo i)
  (∀ c, let r := makeTerm K q I t B i c
    r.cost ≤ u ∧ ∃ N, r.val = some N ∧ TermAt K q I W t Q Z₀ i (fun z => W.F i z - c) B N) ∧
  ∀ (Z : List Point) (b : ℤ → ℤ) (N : TermName) (G : TermGeo σs σl), Sorted Z → TermAt K q I W t Q Z i b B N → Eyes K q t κ Z B.1 G →
    (∀ V x, Sured q t Z Ms → Meet.Top S b (q.H Z) V → S.Col x → let r := askTerm K q I t B G N x
      r.cost ≤ u ∧ ∃ l g, r.val = some (V x, l, g) ∧ IsLeast {z | Wins S b (q.H Z) V z x} l ∧ IsGreatest {z | Wins S b (q.H Z) V z x} g) ∧
    (∀ up c d, let r := weightTerm K q I t B G N up c d
      r.cost ≤ u ∧ TermAt K q I W t Q Z i (shifted up c d b) B r.val) ∧
    ∀ (up : Bool) (Z' : List Point) (G' : TermGeo σs σl) (D : TermEdit), Sorted Z' → Eyes K q t κ Z' B.1 G' → TermTick q t κ up Z Z' B.1 D →
      let r := repair K q I t B G G' N up D
      r.cost ≤ u ∧ TermAt K q I W t Q Z' i b B r.val.1 ∧ ∀ V V', Sured q t Z Ms → Sured q t Z' Ms → Meet.Top S b (q.H Z) V → Meet.Top S b (q.H Z') V' →
        (r.val.2.1 ≤ r.val.2.2 → S.Col r.val.2.1 ∧ S.Col r.val.2.2) ∧ ∀ x, S.Col x → V' x = bent up r.val.2 V x

end RangeLIS.BelowHalf.Piece
