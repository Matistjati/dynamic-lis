module

public import RangeLIS.BelowHalf.PieceEditDefs
public import RangeLIS.BelowHalf.LiveDefs

/-!
# Part 7, a small piece: one name in one term (programs, definitions only)

The geometry is in `PieceDefs.lean`, the whole name in `PieceNameDefs.lean`.

**A cell** (`Cell`) is one live weighted maximum for one name: its sites `s.lo … s.hi`, its first argument, and the four roots. `Ctx`: the readers, the
orders and the selector from which its initial functions are read.

**A term of a name** (`TermName`): one cell for a short index; for a layer two, sites to marks and marks to terminals, the weights of the second being the maxima of the
first. The weights are *normalized*: that of the first site is subtracted. It is added again when a term is read.

In a high term the outputs that an edit changes are those of more than half of the layers (`most`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel

variable {σs σl : Type}

/-! ### Cells -/

/-- Readers, orders and selector of one matrix, for all names. An argument only, never stored. -/
structure Ctx where
  S : Src
  B : Frame
  T : Tree

structure Cell where
  s : Seed
  x0 : ℤ
  R : Dual.Roots

/-- The fixed data of part 5, for the name and the sites of `s`. -/
def Ctx.base (X : Ctx) (s : Seed) (x0 : ℤ) : Dual.Base :=
  ⟨s.lo, s.hi, x0, X.B.x1, X.S.adm, s.coldB X.S, s.coldG X.S X.B X.T, s.coldU X.S X.B X.T, s.coldGap X.S X.B X.T⟩

namespace Cell

/-- The name `i`, with `c` subtracted from all weights; `none` if it has no site with an argument. -/
def make (X : Ctx) (i c : ℤ) : Steps (Option Cell) := do
  let o ← Seed.make X.S X.B i c
  match o with
  | none => return none
  | some s => do
    let x0 ← X.S.adm s.lo
    let R ← Dual.start (X.base s x0)
    return some ⟨s, x0, R⟩

variable (X : Ctx) (m m' : ℤ → ℤ → Steps ℤ) (C : Cell)

/-- The maximum at `x`, the first and the last site that attain it. `m` reads the present matrix. -/
def ask (x : ℤ) : Steps (ℤ × ℤ × ℤ) := Dual.ask (X.base C.s C.x0) m C.R x

def weight (up : Bool) (v w : ℤ) : Steps (Cell × (ℤ × ℤ)) := do
  let r ← Dual.edit (X.base C.s C.x0) m m C.R (Dual.Event.weight (X.base C.s C.x0) up v w)
  return (⟨C.s, C.x0, r.1⟩, r.2)

/-- From the matrix `m` to `m'`; `D` is the mask of the changed entries, for all names. -/
def matrix (up : Bool) (D : Mask) : Steps (Cell × (ℤ × ℤ)) := do
  let c ← Dual.Event.clip (X.base C.s C.x0) D
  let r ← Dual.edit (X.base C.s C.x0) m m' C.R (Dual.Event.matrix up D c.1 c.2)
  return (⟨C.s, C.x0, r.1⟩, r.2)

end Cell

/-! ### Terms -/

inductive TermName where
  | short (C : Cell)
  | high (Ls : Array (Option (Cell × Cell)))

/-- What a term has from the installation. -/
abbrev Birth (σs σl : Type) := TermSt × TermGeo σs σl

def ctxS (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G : TermGeo σs σl) (T : Tree) : Ctx := ⟨srcS K q I t G, q.frame t, T⟩

/-- Sites to marks. -/
def ctxA (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G : TermGeo σs σl) (k : ℕ) (L : LayerSt) : Ctx :=
  ⟨(srcL K q I t G k L.ps).src1, (q.frame2 t L.ps.size).one, L.two.one⟩

/-- Marks to terminals. -/
def ctxB (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G : TermGeo σs σl) (k : ℕ) (L : LayerSt) : Ctx :=
  ⟨(srcL K q I t G k L.ps).src2 (q.frame2 t L.ps.size) L.two.one, (q.frame2 t L.ps.size).two, L.two.two⟩

/-- Both cells of a layer at the installation. -/
def makeLayer (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (G : TermGeo σs σl) (i c : ℤ) (k : ℕ) (L : Option LayerSt) : Steps (Option (Cell × Cell)) :=
  match L with
  | none => do tick; return none
  | some L => do
    let o ← Cell.make (ctxA K q I t G k L) i c
    let o' ← Cell.make (ctxB K q I t G k L) i c
    match o, o' with
    | some C, some C' => return some (C, C')
    | _, _ => return none

/-- The name `i` in a term where it has a site, `c` its first weight there. -/
def makeTerm (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (i c : ℤ) : Steps (Option TermName) :=
  match B.1 with
  | .short T => do
    let o ← Cell.make (ctxS K q I t B.2 T) i c
    return o.map .short
  | .high Ls => do
    let A ← each Ls.size fun k => makeLayer K q I t B.2 i c k (Ls.getD k none)
    return some (.high A)

/-- The better of two answers; for equal values the outer sites. -/
def better : Option (ℤ × ℤ × ℤ) → Option (ℤ × ℤ × ℤ) → Option (ℤ × ℤ × ℤ)
  | none, r => r
  | r, none => r
  | some x, some y => if x.1 < y.1 then some y else if y.1 < x.1 then some x else some (x.1, min x.2.1 y.2.1, max x.2.2 y.2.2)

def bestOf : List (Option (ℤ × ℤ × ℤ)) → Steps (Option (ℤ × ℤ × ℤ))
  | [] => do tick; return none
  | x :: xs => do
    tick
    let r ← bestOf xs
    return better x r

/-- One layer at `x`: the first site of the first mark, and the last site of the last mark. -/
def askLayer (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G : TermGeo σs σl) (x : ℤ) (k : ℕ) (L : Option LayerSt) (C : Option (Cell × Cell)) :
    Steps (Option (ℤ × ℤ × ℤ)) :=
  match L, C with
  | some L, some C => do
    tick
    if C.2.x0 ≤ x then
      let r ← C.2.ask (ctxB K q I t B k L) (G.eyeB K q k) x
      let y ← C.1.ask (ctxA K q I t B k L) (G.eyeA K q k) r.2.1
      let z ← C.1.ask (ctxA K q I t B k L) (G.eyeA K q k) r.2.2
      return some (r.1, y.2.1, z.2.2)
    else return none
  | _, _ => do tick; return none

/-- The maximum of a term at `x`, normalized; the first and the last site. `G`: its present indices. -/
def askTerm (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G : TermGeo σs σl) (N : TermName) (x : ℤ) : Steps (Option (ℤ × ℤ × ℤ)) :=
  match B.1, N with
  | .short T, .short C => do
    let r ← C.ask (ctxS K q I t B.2 T) (G.eyeS K q) x
    return some r
  | .high Ls, .high Cs => do
    let l ← eachFrom (fun k => askLayer K q I t B.2 G x k (Ls.getD k none) (Cs.getD k none)) 0 Ls.size
    bestOf l
  | _, _ => return none

/-! ### Events in one term -/

def weightLayer (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G : TermGeo σs σl) (up : Bool) (c d : ℤ) (k : ℕ) (L : Option LayerSt) (C : Option (Cell × Cell)) :
    Steps (Option (Cell × Cell)) :=
  match L, C with
  | some L, some C => do
    let r ← C.1.weight (ctxA K q I t B k L) (G.eyeA K q k) up c d
    let r' ← C.2.weight (ctxB K q I t B k L) (G.eyeB K q k) up r.2.1 r.2.2
    return some (r.1, r'.1)
  | _, _ => do tick; return none

/-- The normalized weights of the sites `c … d` change by one. -/
def weightTerm (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G : TermGeo σs σl) (N : TermName) (up : Bool) (c d : ℤ) : Steps TermName :=
  match B.1, N with
  | .short T, .short C => do
    let r ← C.weight (ctxS K q I t B.2 T) (G.eyeS K q) up c d
    return .short r.1
  | .high Ls, .high Cs => do
    let A ← each Ls.size fun k => weightLayer K q I t B.2 G up c d k (Ls.getD k none) (Cs.getD k none)
    return .high A
  | _, N => return N

/-- One layer from the indices `G` to `G'`; also the changed outputs of the layer. -/
def editLayer (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B G G' : TermGeo σs σl) (up : Bool) (k : ℕ) (L : Option LayerSt) (C : Option (Cell × Cell))
    (D : Option LegEdit) : Steps (Option (Cell × Cell) × (ℤ × ℤ)) :=
  match L, C, D with
  | some L, some C, some (.one D) => do
    let r ← C.1.matrix (ctxA K q I t B k L) (G.eyeA K q k) (G'.eyeA K q k) up D
    let r' ← C.2.weight (ctxB K q I t B k L) (G.eyeB K q k) up r.2.1 r.2.2
    return (some (r.1, r'.1), r'.2)
  | some L, some C, some (.two D) => do
    let r ← C.2.matrix (ctxB K q I t B k L) (G.eyeB K q k) (G'.eyeB K q k) up D
    return (some (C.1, r.1), r.2)
  | _, C, _ => do tick; return (C, (1, 0))

/-- How many of the intervals contain `x`. -/
def count (x : ℤ) : List (ℤ × ℤ) → Steps ℕ
  | [] => do tick; return 0
  | J :: Js => do
    tick
    let r ← count x Js
    return if J.1 ≤ x ∧ x ≤ J.2 then r + 1 else r

/-- The least begin and the greatest end that more than half of the `d` intervals of `Vs` contain; `none` if there is none. -/
def mostOf (d : ℕ) (Vs : List (ℤ × ℤ)) : List (ℤ × ℤ) → Steps (Option (ℤ × ℤ))
  | [] => do tick; return none
  | J :: Js => do
    tick
    let r ← mostOf d Vs Js
    if J.1 ≤ J.2 then
      let u ← count J.1 Vs
      let w ← count J.2 Vs
      let r₁ := if d < 2 * u then some (match r with | none => (J.1, J.1) | some x => (min x.1 J.1, max x.2 J.1)) else r
      return if d < 2 * w then some (match r₁ with | none => (J.2, J.2) | some x => (min x.1 J.2, max x.2 J.2)) else r₁
    else return r

/-- The places that more than half of the intervals contain, if they form an interval. -/
def most (Vs : List (ℤ × ℤ)) : Steps (ℤ × ℤ) := do
  let d ← lenL Vs
  let r ← mostOf d Vs Vs
  return r.getD (1, 0)

/-- **The repair of one term**, and the outputs of the term that change. -/
def repair (K : Inner σs σl) (q : Spot) (I : Ink) (t : Term) (B : Birth σs σl) (G G' : TermGeo σs σl) (N : TermName) (up : Bool) (D : TermEdit) :
    Steps (TermName × (ℤ × ℤ)) :=
  match B.1, N, D with
  | .short T, .short C, .short D => do
    let r ← C.matrix (ctxS K q I t B.2 T) (G.eyeS K q) (G'.eyeS K q) up D
    return (.short r.1, r.2)
  | .high Ls, .high Cs, .high Ds => do
    let l ← eachFrom (fun k => editLayer K q I t B.2 G G' up k (Ls.getD k none) (Cs.getD k none) (Ds.getD k none)) 0 Ls.size
    let A ← mapL Prod.fst l
    let A ← toArrayL A
    let V ← mapL Prod.snd l
    let J ← most V
    return (.high A, J)
  | _, _, _ => return (N, (1, 0))

end RangeLIS.BelowHalf.Piece
