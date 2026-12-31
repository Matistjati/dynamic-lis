import RangeLIS.PaperText.JCellSpec

/-!
# The small piece of the text, 1: one input in one term (programs, definitions only)

a section of an earlier version of the text, "For one input", "Reading", "A change of the input", "Application", "The gain of a term".  The live maxima are those of a section of an earlier version of the text (`CellT`, `JCellSpec.lean`).

**Text and program.**

| Sentence of a section of an earlier version of the text | Program |
|---|---|
| "in a leaf or a low rectangle one [live maximum], with the rows `s`, the columns `z` and the scores `T(s,z)`" | `TermVerT.short`, `ctxS` |
| "in each layer of a high rectangle two, one behind the other. The first has the rows `s` and the pivots as columns. Its maxima are the weights of the second, which has the pivots as rows and the ends `z` as columns." | `TermVerT.high`, `ctxA`, `ctxB` |
| "As weights of the rows `s` we use `ω_i(s) - ω_i(s∘)`" | argument `c = ω_i(s∘)` of `makeTermT` |
| "We omit pivots below `s∘`, rows above the last pivot, and columns before the first remaining row" | `cellStartT` (`Seed.make`, first column `adm lo`) |
| "A layer without pivots offers nothing." | `none` |
| "In a high rectangle we take the largest value over the layers … the least best row of the term is the least one over the layers that attain the value" | `askTermT`, `bestOf` |
| "Among them the least one belongs to the least best pivot of the second maximum and its least best row in the first" | `askLayerT` |
| "In a layer the first maximum then changes on an interval of pivots, and this is a change of the weights for the second." | `weightLayerT`, `editLayerT` |
| "in a layer a patch for the first maximum and then a change of the weights for the second, or a patch for the second alone" | `editLayerT` |
| "for the first and the last element of each interval that is not empty we count the intervals that contain it, and `J_η` goes from the least to the greatest of these elements that is in more than `Q/2` intervals" | `most` of the library |

**From the library, unchanged**: the structures for all inputs (`Spot`, `Term`, `TermSt`, `TermGeo`, `LayerSt`), their readers (`ctxS`, `ctxA`, `ctxB`, `eyeS`, `eyeA`, `eyeB`), `better`, `bestOf`, `most`.
Difference to the library: only the live maxima, which are those of the text here.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel

variable {σs σl : Type}

/-- **An input in a term**: "in a leaf or a low rectangle one [live maximum]; in each layer of a high rectangle two, one behind the other"; `none` for a layer that offers nothing to this input. -/
inductive TermVerT where
  | short (C : CellT)
  | high (Ls : Array (Option (CellT × CellT)))

/-- Both live maxima of a layer, at birth.  "A layer without pivots offers nothing." -/
def makeLayerT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G : TermGeo σs σl) (i c : ℤ) (k : ℕ) (L : Option LayerSt) : Steps (Option (CellT × CellT)) :=
  match L with
  | none => do tick; return none
  | some L => do
    let o ← cellStartT (ctxA K q I t G k L) i c
    let o' ← cellStartT (ctxB K q I t G k L) i c
    match o, o' with
    | some C, some C' => return some (C, C')
    | _, _ => return none

/-- The input `i` in a term where it has a row, `c = ω_i(s∘)`.  "If a term is not in the tree, its live maxima are started when we need them." -/
def makeTermT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (i c : ℤ) : Steps (Option TermVerT) :=
  match B.1 with
  | .short T => do
    let o ← cellStartT (ctxS K q I t B.2 T) i c
    return o.map .short
  | .high Ls => do
    let A ← each Ls.size fun k => makeLayerT K q I t B.2 i c k (Ls.getD k none)
    return some (.high A)

/-- One layer at `x`: "the least [best row] belongs to the least best pivot of the second maximum and its least best row in the first …, and in the same way we get the greatest one." -/
def askLayerT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G : TermGeo σs σl) (x : ℤ) (k : ℕ) (L : Option LayerSt) (C : Option (CellT × CellT)) :
    Steps (Option (ℤ × ℤ × ℤ)) :=
  match L, C with
  | some L, some C => do
    tick
    if C.2.x0 ≤ x then
      let r ← C.2.askT (ctxB K q I t B k L) (G.eyeB K q k) x
      let y ← C.1.askT (ctxA K q I t B k L) (G.eyeA K q k) r.2.1
      let z ← C.1.askT (ctxA K q I t B k L) (G.eyeA K q k) r.2.2
      return some (r.1, y.2.1, z.2.2)
    else return none
  | _, _ => do tick; return none

/-- The maximum of a term at `x`, without `ω_i(s∘)`, the least and the greatest best row.  "In a high rectangle we take the largest value over the layers."  `G`: the present structures of the term. -/
def askTermT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G : TermGeo σs σl) (N : TermVerT) (x : ℤ) : Steps (Option (ℤ × ℤ × ℤ)) :=
  match B.1, N with
  | .short T, .short C => do
    let r ← C.askT (ctxS K q I t B.2 T) (G.eyeS K q) x
    return some r
  | .high Ls, .high Cs => do
    let l ← eachFrom (fun k => askLayerT K q I t B.2 G x k (Ls.getD k none) (Cs.getD k none)) 0 Ls.size
    bestOf l
  | _, _ => return none

/-- "In a layer the first maximum then changes on an interval of pivots, and this is a change of the weights for the second." -/
def weightLayerT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G : TermGeo σs σl) (up : Bool) (c d : ℤ) (k : ℕ) (L : Option LayerSt) (C : Option (CellT × CellT)) :
    Steps (Option (CellT × CellT)) :=
  match L, C with
  | some L, some C => do
    let r ← C.1.weightT (ctxA K q I t B k L) (G.eyeA K q k) up c d
    let r' ← C.2.weightT (ctxB K q I t B k L) (G.eyeB K q k) up r.2.1 r.2.2
    return some (r.1, r'.1)
  | _, _ => do tick; return none

/-- "In such a term the weights change by `τ` on a part of the rows"; here the rows are `c … d`. -/
def weightTermT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G : TermGeo σs σl) (N : TermVerT) (up : Bool) (c d : ℤ) : Steps TermVerT :=
  match B.1, N with
  | .short T, .short C => do
    let r ← C.weightT (ctxS K q I t B.2 T) (G.eyeS K q) up c d
    return .short r.1
  | .high Ls, .high Cs => do
    let A ← each Ls.size fun k => weightLayerT K q I t B.2 G up c d k (Ls.getD k none) (Cs.getD k none)
    return .high A
  | _, N => return N

/-- One layer from the structures `G` to `G'`: "in a layer a patch for the first maximum and then a change of the weights for the second, or a patch for the second alone"; also the ends at which its value changes. -/
def editLayerT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G G' : TermGeo σs σl) (up : Bool) (k : ℕ) (L : Option LayerSt) (C : Option (CellT × CellT))
    (D : Option LegEdit) : Steps (Option (CellT × CellT) × (ℤ × ℤ)) :=
  match L, C, D with
  | some L, some C, some (.one D) => do
    let r ← C.1.matrixT (ctxA K q I t B k L) (G.eyeA K q k) (G'.eyeA K q k) up D
    let r' ← C.2.weightT (ctxB K q I t B k L) (G.eyeB K q k) up r.2.1 r.2.2
    return (some (r.1, r'.1), r'.2)
  | some L, some C, some (.two D) => do
    let r ← C.2.matrixT (ctxB K q I t B k L) (G.eyeB K q k) (G'.eyeB K q k) up D
    return (some (C.1, r.1), r.2)
  | _, C, _ => do tick; return (C, (1, 0))

/-- **The change of one term, and `J_η`.**  "In each changed term we carry out the change of the live maxima …: in a leaf or a low rectangle a patch"; "In a leaf or a low rectangle `J_η` was returned by the live maximum.  In a high rectangle each of the `Q` layers
returned the interval of the ends at which *its* value changes … Let `J_η` be the set of the `z` that are in more than half of these `Q` intervals" (`most`, with `Q` empty or non-empty intervals). -/
def repairT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G G' : TermGeo σs σl) (N : TermVerT) (up : Bool) (D : TermEdit) :
    Steps (TermVerT × (ℤ × ℤ)) :=
  match B.1, N, D with
  | .short T, .short C, .short D => do
    let r ← C.matrixT (ctxS K q I t B.2 T) (G.eyeS K q) (G'.eyeS K q) up D
    return (.short r.1, r.2)
  | .high Ls, .high Cs, .high Ds => do
    let l ← eachFrom (fun k => editLayerT K q I t B.2 G G' up k (Ls.getD k none) (Cs.getD k none) (Ds.getD k none)) 0 Ls.size
    let A ← mapL Prod.fst l
    let A ← toArrayL A
    let V ← mapL Prod.snd l
    let J ← most V
    return (.high A, J)
  | _, _, _ => return (N, (1, 0))

end RangeLIS.PaperText.Below
