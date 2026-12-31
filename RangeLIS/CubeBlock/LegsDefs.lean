module

public import RangeLIS.CubeBlock.Programs
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.StaticDefs

/-!
# All legs on one side of a layer: the programs, reading and changing a stage

The points beyond the sources are cut into pieces of `T` ranks. Between two neighbouring cuts lies a strip, and above each cut but the
first the scores from the sources to its vertices are known: the static scores of the points at the build plus the logged
changes (a store of part 2 for each cut, with cells `(source, vertex)`). A selector for each strip but the first finds best vertices.

* `cutS`: a cut of the form `above X Y L`, read from the array of `L` by one binary search. The first cut is of this form too: the lowest cut
  through the sources is `above` of the corners between them (`cornersS`). So **the eye of `V` is never used**.
* `editS`, `headS`: the strip of the point is changed. The columns that gain at its upper cut come from the moves of its cells: for the first strip
  by a sweep over sources and moves (`sweepS`), for the others by `WaveOps.edit`. Then they pass the later strips (`crossS`). Questions
  are always asked in the state with the point, so an insertion changes a stage first and a deletion asks first.

Spans that the wave returns are clipped to the diagonals (`clip`), since `Gains` says nothing outside.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K8

open RangeLIS Steps K3

/-- The points that define a cut `above X Y L`: positions grow, keys fall. -/
abbrev Cut := Array Point

/-- `above X Y a.toList s`. The bound of a point is its position before the search result, its key from there on. -/
def cutS (X Y : ℤ) (a : Cut) (s : ℤ) : Steps ℤ := do
  let i ← first 0 (a.size - 1) fun i => do
    tick
    return decide ((a.getD i.toNat (0, 0)).2 ≤ (a.getD i.toNat (0, 0)).1 + s)
  let x := min X (Y - s)
  let x := if i < a.size then min x ((a.getD i.toNat (0, 0)).1 - 1) else x
  let x := if 1 ≤ i then min x ((a.getD (i.toNat - 1) (0, 0)).2 - 1 - s) else x
  return max (max 0 (-s)) x

/-- The programs of the five parts. -/
structure Parts (γ τ σ δ : Type) where
  dom : DomOps δ
  snap : SnapOps γ
  sel : SelOps σ
  strip : StripOps τ
  wave : WaveOps

/-- What does not change. -/
structure Env (γ : Type) where
  n : ℕ
  X : ℤ
  Y : ℤ
  src : List Point
  snap : γ

/-- A strip, its two cuts, its selector, and the logged changes of the scores at its lower cut. -/
structure Stage (τ σ δ : Type) where
  lo : Cut
  hi : Cut
  strip : τ
  sel : σ
  log : δ

structure Leg (γ τ σ δ : Type) where
  env : Env γ
  /-- the present points -/
  live : δ
  /-- the upper cut of the first strip -/
  hi : Cut
  strip : τ
  rest : List (Stage τ σ δ)
  /-- the logged changes at the line `position = X` -/
  log : δ

variable {γ τ σ δ α : Type} (A : Parts γ τ σ δ) (E : Env γ)

/-! ### Reading -/

/-- The score from source `i` to vertex `w` of a cut. -/
def scoreS (lo : Cut) (log : δ) (i : ℕ) (w : ℤ) : Steps ℤ := do
  let x ← cutS E.X E.Y lo w
  let b ← A.snap.read E.snap i (x, x + w)
  let l ← A.dom.sum log i w
  return b + l

def eyes (lo hi : Cut) (strip : τ) (log : δ) : Eyes := ⟨cutS E.X E.Y lo, cutS E.X E.Y hi, scoreS A E lo log, A.strip.read strip⟩

def Stage.eyes (g : Stage τ σ δ) : Eyes := K8.eyes A E g.lo g.hi g.strip g.log

def Stage.probe (g : Stage τ σ δ) : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ) := A.sel.probe (g.eyes A E) g.sel

/-! ### One change passes the later strips -/

/-- Add `v` to the entries `a … b` of source `i`. -/
def boxS (d : δ) (i : ℕ) (a b v : ℤ) : Steps δ := do
  tick
  let d ← A.dom.add d (i - 1) (a - 1) v
  let d ← A.dom.add d (i - 1) b (-v)
  let d ← A.dom.add d i (a - 1) (-v)
  A.dom.add d i b v

/-- The scores of source `i` change by `v` at the vertices `a … b` of the lower cut. -/
def liftS (v : ℤ) (g : Stage τ σ δ) (i : ℕ) (a b : ℤ) : Steps (Stage τ σ δ) := do
  let l ← boxS A g.log i a b v
  let g := { g with log := l }
  let s ← A.sel.source (g.eyes A E) g.sel i a b
  return { g with sel := s }

/-- For each source with a span, from number `i` on. -/
def eachS (f : α → ℕ → ℤ → ℤ → Steps α) : α → ℕ → List Span → Steps α
  | x, _, [] => do
    tick
    return x
  | x, i, none :: o => do
    tick
    eachS f x (i + 1) o
  | x, i, some I :: o => do
    tick
    let y ← f x i I.1 I.2
    eachS f y (i + 1) o

/-- Only the diagonals `−X … Y`. -/
def clip (X Y : ℤ) : Span → Span
  | none => none
  | some I => if max I.1 (-X) ≤ min I.2 Y then some (max I.1 (-X), min I.2 Y) else none

/-- The spans at the upper cut from those at the lower one. -/
def passesS (g : Stage τ σ δ) : ℕ → List Point → List Span → Steps (List Span)
  | _, [], _ => do
    tick
    return []
  | _, _ :: _, [] => do
    tick
    return []
  | i, _ :: ps, none :: o => do
    tick
    let r ← passesS g (i + 1) ps o
    return none :: r
  | i, p :: ps, some I :: o => do
    tick
    let c ← A.wave.pass E.n E.X E.Y (g.probe A E i) p (cutS E.X E.Y g.hi) I.1 I.2
    let r ← passesS g (i + 1) ps o
    return clip E.X E.Y c :: r

def crossS (up : Bool) (g : Stage τ σ δ) (o : List Span) : Steps (Stage τ σ δ × List Span) := do
  tick
  if up then
    let g' ← eachS (liftS A E 1) g 0 o
    let o' ← passesS A E g' 0 E.src o
    return (g', o')
  else
    let o' ← passesS A E g 0 E.src o
    let g' ← eachS (liftS A E (-1)) g 0 o
    return (g', o')

def carryS (up : Bool) : List (Stage τ σ δ) → List Span → Steps (List (Stage τ σ δ) × List Span)
  | [], o => do
    tick
    return ([], o)
  | g :: gs, o => do
    tick
    let c ← crossS A E up g o
    let r ← carryS up gs c.2
    return (c.1 :: r.1, r.2)

/-! ### The strip of the point -/

/-- The moves in the other direction. -/
def swap (m : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (m.1, m.2.2, m.2.1)

/-- The point lies in the strip of `g`. -/
def editS (up : Bool) (z : Point) (g : Stage τ σ δ) : Steps (Stage τ σ δ × List Span) := do
  tick
  let t ← A.strip.toggle g.strip z
  let g' := { g with strip := t.1 }
  let s ← A.sel.strip (g'.eyes A E) g.sel z t.2.1 t.2.2
  let g' := { g' with sel := s }
  if up then
    let o ← A.wave.edit E.n E.X E.Y (g'.probe A E) E.src (cutS E.X E.Y g.hi) t.2.1
    let o ← mapL (clip E.X E.Y) o
    return (g', o)
  else
    let mv ← mapL swap t.2.1
    let o ← A.wave.edit E.n E.X E.Y (g.probe A E) E.src (cutS E.X E.Y g.hi) mv
    let o ← mapL (clip E.X E.Y) o
    return (g', o)

/-- The point is past the lower cut of the first stage. -/
def enterS (up : Bool) (z : Point) : List (Stage τ σ δ) → Steps (List (Stage τ σ δ) × List Span)
  | [] => do
    tick
    return ([], [])
  | g :: gs => do
    tick
    let x ← cutS E.X E.Y g.hi (z.2 - z.1)
    if x < z.1 then
      let r ← enterS up z gs
      return (g :: r.1, r.2)
    else
      let e ← editS A E up z g
      let r ← carryS A E up gs e.2
      return (e.1 :: r.1, r.2)

/-- The columns that gain for the next row, if the cell of the row edge between moves from column `c` to `c'`. -/
def glue (o : Span) (c c' : ℤ) : Span :=
  if c' < c then
    match o with
    | none => some (c' + 1, c)
    | some I => some (min I.1 (c' + 1), max I.2 c)
  else
    match o with
    | none => none
    | some I => if I.1 = c + 1 then if I.2 = c' then none else some (c' + 1, I.2) else some (I.1, c)

/-- The first strip: its rows are the sources. Moves sorted by their row edge; `o` is the span of the rows after the moves so far. -/
def sweepS : List Point → List (ℤ × ℤ × ℤ) → Span → Steps (List Span)
  | [], _, _ => do
    tick
    return []
  | _ :: ps, [], o => do
    tick
    let r ← sweepS ps [] o
    return o :: r
  | p :: ps, m :: mv, o => do
    tick
    if m.1 < p.2 - p.1 then sweepS (p :: ps) mv (glue o m.2.1 m.2.2)
    else
      let r ← sweepS ps (m :: mv) o
      return o :: r
termination_by ps mv => ps.length + mv.length
decreasing_by all_goals simp only [List.length_cons]; omega

def headS (up : Bool) (z : Point) (s : τ) : Steps (τ × List Span) := do
  tick
  let t ← A.strip.toggle s z
  let mv ← mapL (if up then id else swap) t.2.1
  let l ← lenL mv
  let mv ← ofPair (msort (fun a b => decide (a.1 ≤ b.1)) l mv)
  let o ← sweepS E.src mv none
  return (t.1, o)

end K8

end DynLIS.CubeBlock
