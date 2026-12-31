import RangeLIS.PaperText.FRouteMain
import RangeLIS.PaperText.FPieceTime
import RangeLIS.PaperText.FTilingMain
import RangeLIS.BelowHalf.PieceKit
import RangeLIS.BelowHalf.SnapStart

/-!
# The procedure `Route` as a counted program (a section of an earlier version of the text)

The running times of `lem:route`, for the procedure of the text and for *any* paths.  The programs are written in the step-counting monad `Steps` of the
library (`COST_MODEL.md`), over the operations of a small piece (`Kit`): installation, event with its ticket, application of a ticket, change of an input,
one value or one interval change of a stored profile.  `runT_spec` (`FTimeRoute.lean`) bounds their steps for every `Kit` with the contract `Kit.Good`;
`FTimeReal.lean` puts in the small piece of the library, and `lem_route_time` is in `FTimeMain.lean`.

**State.**  A piece has its slab, its version, its age and its points (a search tree by slots).  A source has a list of cells, one for each piece of its path, *the last piece
first*, with the version, the profile at the left cut (the input) and the version of the input; and the profile at `X`.
So the pieces of a path that contain a slot `c` or lie to the right of it are the first ones of the list.
-/

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame Start)

variable {ρ γ τ ν σ : Type}

structure TPiece (γ : Type) where
  a : ℤ
  b : ℤ
  ver : γ
  age : ℕ
  pts : Shelf

structure TCell (ρ γ ν : Type) where
  a : ℤ
  b : ℤ
  ver : γ
  inp : ρ
  name : ν

structure TLine (ρ γ ν : Type) where
  num : ℕ
  src : ℤ × ℤ
  cells : List (TCell ρ γ ν)
  out : ρ

structure TRoute (ρ γ ν : Type) where
  pieces : List (TPiece γ)
  lines : List (TLine ρ γ ν)

/-- A ticket with its piece and the next version. -/
structure TTick (γ τ : Type) where
  a : ℤ
  b : ℤ
  ver : γ
  tkt : τ

/-! ### A new copy of a piece, at the birth of the route or later

`look` finds the present input of a source if the source is active in the piece; `put` writes the new version into the list of the source. -/

/-- The inputs of the active sources, in the order of the sources. -/
def gatherT (look : TLine ρ γ ν → Steps (Option ρ)) : List (TLine ρ γ ν) → Steps (List (ℤ × ρ))
  | [] => do tick; return []
  | l :: ls => do
    tick
    let r ← gatherT look ls
    let o ← look l
    match o with
    | some w => return (l.src.2, w) :: r
    | none => return r

/-- The first versions `ys` of the inputs, written to the active sources. -/
def spreadT (look : TLine ρ γ ν → Steps (Option ρ)) (put : TLine ρ γ ν → ρ → ν → Steps (TLine ρ γ ν)) : List ν → List (TLine ρ γ ν) → Steps (List (TLine ρ γ ν))
  | _, [] => do tick; return []
  | ys, l :: ls => do
    tick
    let o ← look l
    match o, ys with
    | some w, y :: ys' =>
      let r ← spreadT look put ys' ls
      let l' ← put l w y
      return l' :: r
    | _, _ =>
      let r ← spreadT look put ys ls
      return l :: r

/-- "Build it for the present points and profiles." -/
def makeT (K : Kit ρ γ τ ν) (lo hi : ℤ) (L : ℤ × ℤ) (look : TLine ρ γ ν → Steps (Option ρ)) (put : γ → TLine ρ γ ν → ρ → ν → Steps (TLine ρ γ ν))
    (Z : List Pt) (ls : List (TLine ρ γ ν)) : Steps (TPiece γ × List (TLine ρ γ ν)) := do
  let is ← gatherT look ls
  let g ← K.build ⟨L.1, L.2, lo, hi⟩ is Z
  let S ← Shelf.fill L.1 L.2 Z
  let ls' ← spreadT look (put g.1) g.2 ls
  return (⟨L.1, L.2, g.1, 0, S⟩, ls')

/-! ### The birth of the route -/

/-- The number of the first point with a slot `> a`, by binary search. -/
def cutT (A : Array Pt) (a : ℤ) : Steps ℤ :=
  DynLIS.CubeBlock.K3.first 0 ((A.size : ℤ) - 1) fun i => return decide (a < (A.getD i.toNat (0, 0)).1)

/-- The points from number `i` on with slots `≤ b`; at most `k` of them. -/
def takeT (A : Array Pt) (b : ℤ) : ℕ → ℕ → Steps (List Pt)
  | 0, _ => do tick; return []
  | k + 1, i => do
    tick
    match A[i]? with
    | none => return []
    | some z =>
      if z.1 ≤ b then
        let r ← takeT A b k (i + 1)
        return z :: r
      else return []

/-- The points in the slab `L`: "The points are divided among the pieces by sorting." -/
def sliceT (A : Array Pt) (L : ℤ × ℤ) : Steps (List Pt) := do
  let i ← cutT A L.1
  takeT A L.2 A.size i.toNat

/-- The sources without pieces, with the profile at `X`, from the static scores `mk`. -/
def linesT (mk : ℕ → Pt → ℤ → Steps ρ) (X : ℤ) : List (ℕ × Pt) → Steps (List (TLine ρ γ ν))
  | [] => do tick; return []
  | v :: vs => do
    tick
    let o ← mk v.1 v.2 X
    let r ← linesT mk X vs
    return ⟨v.1, v.2, [], o⟩ :: r

/-- At the birth: is the piece on the path of the source?  Then its input is the profile from the static scores. -/
def lookB (on : ℕ → ℤ × ℤ → Steps Bool) (mk : ℕ → Pt → ℤ → Steps ρ) (L : ℤ × ℤ) (l : TLine ρ γ ν) : Steps (Option ρ) := do
  let b ← on l.num L
  if b then
    let w ← mk l.num l.src L.1
    return some w
  else return none

def putB (L : ℤ × ℤ) (g : γ) (l : TLine ρ γ ν) (w : ρ) (y : ν) : Steps (TLine ρ γ ν) :=
  return { l with cells := ⟨L.1, L.2, g, w, y⟩ :: l.cells }

/-- All pieces, one after the other. -/
def piecesT (K : Kit ρ γ τ ν) (lo hi : ℤ) (on : ℕ → ℤ × ℤ → Steps Bool) (mk : ℕ → Pt → ℤ → Steps ρ) (A : Array Pt) :
    List (ℤ × ℤ) → List (TLine ρ γ ν) → Steps (List (TPiece γ) × List (TLine ρ γ ν))
  | [], ls => do tick; return ([], ls)
  | L :: Ls, ls => do
    tick
    let Z ← sliceT A L
    let p ← makeT K lo hi L (lookB on mk L) (putB L) Z ls
    let r ← piecesT K lo hi on mk A Ls p.2
    return (p.1 :: r.1, r.2)

/-- **The birth of the route.**  `W` are the static scores, `Ps` the pieces (from west to east, by their right ends), `vs` the sources with their numbers, `Z` the points of the route by
slots; `on i L` says whether the piece `L` is on the path of the source `i`. -/
def buildT (K : Kit ρ γ τ ν) (W : Start σ ρ) (on : ℕ → ℤ × ℤ → Steps Bool) (lo hi X : ℤ) (Ps : List (ℤ × ℤ)) (vs : List (ℕ × Pt)) (Z : List Pt) :
    Steps (TRoute ρ γ ν) := do
  let ps ← mapL Prod.snd vs
  let o ← W.build ps Z
  let A ← toArrayL Z
  let ls ← linesT (fun i p x => W.root hi o i p x) X vs
  let r ← piecesT K lo hi on (fun i p x => W.root hi o i p x) A Ps ls
  return ⟨r.1, r.2⟩

/-! ### An event -/

/-- "for each piece that contains the slot of `c*`: prepare the event; this gives a ticket". -/
def ticketsT (K : Kit ρ γ τ ν) (z : Pt) (up : Bool) : List (TPiece γ) → Steps (List (TPiece γ) × List (TTick γ τ))
  | [] => do tick; return ([], [])
  | p :: ps => do
    tick
    let r ← ticketsT K z up ps
    if p.a < z.1 ∧ z.1 ≤ p.b then
      let g ← K.edit p.ver z up
      let S ← p.pts.put z up
      return (⟨p.a, p.b, g.1, p.age + 1, S⟩ :: r.1, ⟨p.a, p.b, g.1, g.2⟩ :: r.2)
    else return (p :: r.1, r.2)

/-- The ticket of the piece `(a,b]`. -/
def findT (a b : ℤ) : List (TTick γ τ) → Steps (Option (TTick γ τ))
  | [] => do tick; return none
  | t :: ts => do
    tick
    if t.a = a ∧ t.b = b then return some t else findT a b ts

/-- "`L` := the piece on the path of `v` that contains this slot; apply the ticket of `L` to the input of `v`; … while `I ≠ ∅`: …; `L` := the next piece of the path;
change the input of `v` in `L` by `±1` on `I`; `I` := the interval on which the output changes."  The walk goes from the last piece of the path down to `L`, and the changes are made on the
way back. -/
def passT (K : Kit ρ γ τ ν) (x : ℤ) (ts : List (TTick γ τ)) : List (TCell ρ γ ν) → Steps (List (TCell ρ γ ν) × Wave)
  | [] => do tick; return ([], .none)
  | c :: cs => do
    tick
    if c.a < x then
      let t ← findT c.a c.b ts
      match t with
      | none => return (c :: cs, .none)
      | some t =>
        let y ← K.apply t.tkt c.name
        return (⟨c.a, c.b, t.ver, c.inp, y.1⟩ :: cs, y.2)
    else
      let r ← passT K x ts cs
      if r.2.lo ≤ r.2.hi then
        let v ← K.fix c.inp r.2
        let y ← K.shift c.ver c.name r.2
        return (⟨c.a, c.b, c.ver, v, y.1⟩ :: r.1, y.2)
      else return (c :: r.1, r.2)

/-- "for each source `v` to the left of the slot of `c*`".  Also the intervals on which the profiles at `X` change. -/
def passesT (K : Kit ρ γ τ ν) (x : ℤ) (ts : List (TTick γ τ)) : List (TLine ρ γ ν) → Steps (List (TLine ρ γ ν) × List Wave)
  | [] => do tick; return ([], [])
  | l :: ls => do
    tick
    let r ← passesT K x ts ls
    if l.src.1 < x then
      let y ← passT K x ts l.cells
      let o ← K.fix l.out y.2
      return (⟨l.num, l.src, y.1, o⟩ :: r.1, y.2 :: r.2)
    else return (l :: r.1, .none :: r.2)

/-- The input of the piece `(a,b]`, if this is the piece of the path that contains the slot `x`. -/
def cellT (x a b : ℤ) : List (TCell ρ γ ν) → Steps (Option ρ)
  | [] => do tick; return none
  | c :: cs => do
    tick
    if c.a < x then return (if c.a = a ∧ c.b = b then some c.inp else none) else cellT x a b cs

/-- A new cell in the place of the one that contains the slot `x`. -/
def swapT (x : ℤ) (c' : TCell ρ γ ν) : List (TCell ρ γ ν) → Steps (List (TCell ρ γ ν))
  | [] => do tick; return []
  | c :: cs => do
    tick
    if c.a < x then return c' :: cs
    else
      let r ← swapT x c' cs
      return c :: r

def lookR (x : ℤ) (L : ℤ × ℤ) (l : TLine ρ γ ν) : Steps (Option ρ) := if l.src.1 < x then cellT x L.1 L.2 l.cells else return none

def putR (x : ℤ) (L : ℤ × ℤ) (g : γ) (l : TLine ρ γ ν) (w : ρ) (y : ν) : Steps (TLine ρ γ ν) := do
  let cs ← swapT x ⟨L.1, L.2, g, w, y⟩ l.cells
  return { l with cells := cs }

/-- "for each piece of the first line that has had `S` events since its birth: build it again for the present points and profiles". -/
def rebuildT (K : Kit ρ γ τ ν) (S : ℕ) (lo hi x : ℤ) : List (TPiece γ) → List (TLine ρ γ ν) → Steps (List (TPiece γ) × List (TLine ρ γ ν))
  | [], ls => do tick; return ([], ls)
  | p :: ps, ls => do
    tick
    let r ← rebuildT K S lo hi x ps ls
    if (p.a < x ∧ x ≤ p.b) ∧ S ≤ p.age then
      let Z ← p.pts.list
      let q ← makeT K lo hi (p.a, p.b) (lookR x (p.a, p.b)) (putR x (p.a, p.b)) Z r.2
      return (q.1 :: r.1, q.2)
    else return (p :: r.1, r.2)

/-- **The procedure `Route(c*,±)`.**  It also returns, for each source, the interval and the sign of the change of its profile at `X`, and the tickets with their pieces. -/
def eventT (K : Kit ρ γ τ ν) (S : ℕ) (lo hi : ℤ) (R : TRoute ρ γ ν) (z : Pt) (up : Bool) : Steps (TRoute ρ γ ν × List Wave × List (TTick γ τ)) := do
  if lo < z.2 ∧ z.2 ≤ hi then
    let t ← ticketsT K z up R.pieces
    let l ← passesT K z.1 t.2 R.lines
    let r ← rebuildT K S lo hi z.1 t.1 l.1
    return (⟨r.1, r.2⟩, l.2, t.2)
  else return (R, [], [])

/-- A sequence of events. -/
def runT (K : Kit ρ γ τ ν) (S : ℕ) (lo hi : ℤ) : TRoute ρ γ ν → List Ev → Steps (TRoute ρ γ ν)
  | R, [] => do tick; return R
  | R, e :: es => do
    tick
    let r ← eventT K S lo hi R e.c e.ins
    runT K S lo hi r.1 es

end RangeLIS.PaperText.Below
