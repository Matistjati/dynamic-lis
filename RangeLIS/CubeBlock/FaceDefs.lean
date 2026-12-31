module

public import RangeLIS.CubeBlock.Programs
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.StaticDefs

/-!
# From the grid to the interface of the outer half: the programs

A block is the strip `l < position ≤ r` with values from `-n` to `n`. A threshold outside this range is moved to its end, which changes no
score.

* **Legs of a layer** (`legOps`): two states of part 7. The upper one has the points above and to the right of some pivot; its cut is the highest
  one through the pivots (`roofS`, an eye that part 7 need not read). The lower one has the other points, turned by `z ↦ (X + 1 - x, Y + 1 - y)`,
  with the pivots turned by `(X - x, Y - y)`, in the opposite order. So its points are odd and its pivots even. `sideS` finds the side of a
  point by one search in the array of the pivots.
* **Short window** (`shortOps`): one state of part 5 between the extreme cuts. After an event the moved cells are sorted by their new and by their
  old column. Both lists have the same columns; in each of these the rows that gain are a stretch `u < s ≤ v` between two moved cells, and one
  step of `sweepS` replaces `u` or `v`.
* Intervals of keys become intervals of values with one division (`Frame.ceil`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K9

open RangeLIS Steps K3

/-- The width `M`, the greatest threshold `U`, and the left end of the strip. -/
structure Frame where
  M : ℤ
  U : ℤ
  l : ℤ

namespace Frame

variable (F : Frame)

def X : ℤ := 2 * F.M
def Y : ℤ := 2 * (2 * F.M + 1) * (2 * F.U + 1)
def point (z : Point) : Point := codePoint F.M F.U F.l z
def pivot (p : Point) : Point := codePivot F.M F.U F.l p
def key (i : ℤ) : ℤ := codeValue F.M F.U i

/-- The first value whose key is at least `x`. -/
def ceil (x : ℤ) : ℤ := -(-x / (4 * F.M + 2)) - F.U - 1

/-- A threshold between `-U` and `U`. -/
def clamp (i : ℤ) : ℤ := min (max i (-F.U)) F.U

/-- A turned point, and a turned pivot. -/
def turn (z : Point) : Point := (F.X + 1 - z.1, F.Y + 1 - z.2)
def back (p : Point) : Point := (F.X - p.1, F.Y - p.2)

/-- The columns whose key is in a span. -/
def jump : Span → Option Jump
  | none => none
  | some I =>
    let a := F.ceil I.1
    let b := F.ceil (I.2 + 1)
    if a < b ∧ a ≤ F.U then some ⟨a, if b ≤ F.U then some b else none⟩ else none

/-- The thresholds below the value `y` whose turned key is in a span. -/
def band (y : ℤ) : Span → Option Band
  | none => none
  | some I =>
    let a := F.ceil (F.Y - I.2)
    let b := min (F.ceil (F.Y - I.1 + 1) - 1) (y - 1)
    if a ≤ b ∧ -F.U ≤ b then some ⟨0, none, if a ≤ -F.U then none else some a, b⟩ else none

/-- The thresholds with keys in `u + 1 … v`, in the columns `c … t`; `a` is the lower end of the window. -/
def strip (a : Option ℤ) (c t u v : ℤ) : Option Band :=
  let c0 := max (F.ceil (c + F.X)) (-F.U)
  let c1 := F.ceil (t + 1 + F.X) - 1
  let r0 := F.ceil (u + 1)
  let r1 := min (F.ceil (v + 1) - 1) F.U
  if c0 ≤ c1 ∧ c0 ≤ F.U ∧ r0 ≤ r1 ∧ -F.U ≤ r1 then
    some ⟨c0, if c1 < F.U then some c1 else none, if r0 ≤ -F.U then a else match a with | none => some r0 | some a => some (max a r0), r1⟩
  else none

end Frame

/-- The frame of a strip, and the bound for its coordinates that parts 5 and 7 are given. -/
def frame (n : ℕ) (l r : ℤ) : Frame := ⟨r - l, n + 1, l⟩
def size (n : ℕ) : ℕ := 26 * n * n + 6

/-! ### The legs of a layer -/

/-- The pivots, the points beyond them, and the turned other points. -/
structure Face (σ : Type) where
  piv : Array Point
  up : σ
  dn : σ

/-- Is the point above and to the right of some pivot? -/
def sideS (a : Array Point) (z : Point) : Steps Bool := do
  let i ← first 0 (a.size - 1) fun i => do
    tick
    return decide ((a.getD i.toNat (0, 0)).1 < z.1)
  return decide (i < a.size ∧ (a.getD i.toNat (0, 0)).2 < z.2)

/-- The coded points beyond the pivots, and the turned other points in the opposite order, before `acc`. -/
def splitS (F : Frame) (a : Array Point) : List Point → List Point → Steps (List Point × List Point)
  | [], acc => do
    tick
    return ([], acc)
  | z :: Z, acc => do
    tick
    let b ← sideS a z
    if b then
      let r ← splitS F a Z acc
      return (F.point z :: r.1, r.2)
    else splitS F a Z (F.turn (F.point z) :: acc)

/-- The turned pivots in the opposite order. -/
def backS (F : Frame) : List Point → List Point → Steps (List Point)
  | [], acc => do
    tick
    return acc
  | p :: ps, acc => do
    tick
    backS F ps (F.back (F.pivot p) :: acc)

/-- The highest cut through the coded pivots `src`, before it is kept inside the box. -/
def roofS (F : Frame) (s : ℤ) : List Point → Steps ℤ
  | [] => do
    tick
    return min F.X (F.Y - s)
  | p :: ps => do
    tick
    let r ← roofS F s ps
    return min r (max p.1 (p.2 - s))

def cutS (F : Frame) (src : List Point) (s : ℤ) : Steps ℤ := do
  let r ← roofS F s src
  return max (max 0 (-s)) r

/-- The turned cut. -/
def turnS (F : Frame) (src : List Point) (s : ℤ) : Steps ℤ := do
  let r ← cutS F src (F.Y - F.X - s)
  return F.X - r

/-- The spans of the turned pivots belong to the pivots in the opposite order; `t` pivots are left. -/
def bandsS (F : Frame) (a : Array Point) : List Span → ℕ → List (Option Band × Option Jump) → Steps (List (Option Band × Option Jump))
  | [], _, acc => do
    tick
    return acc
  | o :: os, t, acc => do
    tick
    bandsS F a os (t - 1) ((F.band (a.getD (t - 1) (0, 0)).2 o, none) :: acc)

variable {σ τ : Type}

def legBuildS (O : SideOps σ) (T n : ℕ) (F : Frame) (pts ps : List Point) : Steps (Face σ) := do
  tick
  let a ← toArrayL ps
  let src ← mapL F.pivot ps
  let bk ← backS F ps []
  let Z ← splitS F a pts []
  let u ← O.build (size n) T F.X F.Y (cutS F src) src Z.1
  let d ← O.build (size n) T F.X F.Y (turnS F src) bk Z.2
  return ⟨a, u, d⟩

def legFrontS (O : SideOps σ) (F : Frame) (s : Face σ) (t : ℕ) (i : ℤ) : Steps ℤ := do
  tick
  if (s.piv.getD t (0, 0)).2 ≤ i then return 0
  else O.read s.dn (s.piv.size - 1 - t) (F.Y - F.key (F.clamp i))

def legBackS (O : SideOps σ) (F : Frame) (s : Face σ) (t : ℕ) (j : ℤ) : Steps ℤ := do
  tick
  O.read s.up t (F.key (F.clamp j))

def legEventS (O : SideOps σ) (F : Frame) (s : Face σ) (z : Point) : Steps (Face σ × Face σ × List (Option Band × Option Jump)) := do
  tick
  let b ← sideS s.piv z
  if b then
    let u ← O.toggle s.up (F.point z)
    let o ← mapL (fun I => (none, F.jump I)) u.2
    return (s, { s with up := u.1 }, o)
  else
    let d ← O.toggle s.dn (F.turn (F.point z))
    let o ← bandsS F s.piv d.2 s.piv.size []
    return (s, { s with dn := d.1 }, o)

/-! ### A short window -/

/-- The lower end of the window, and the strip of all its points. -/
structure Whole (τ : Type) where
  a : Option ℤ
  strip : τ

/-- The lowest and the highest cut. -/
def lowS (s : ℤ) : Steps ℤ := do
  tick
  return max 0 (-s)

def highS (F : Frame) (s : ℤ) : Steps ℤ := do
  tick
  return min F.X (F.Y - s)

/-- The moved cells with the same column: the column, the row that gets its cell there, the row that had it. -/
def pairS : List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ) → Steps (List (ℤ × ℤ × ℤ))
  | [], _ => do
    tick
    return []
  | _ :: _, [] => do
    tick
    return []
  | m :: A, m' :: B => do
    tick
    let r ← pairS A B
    return (m.2.2, m.1, m'.1) :: r

/-- The gaining rows `u < s ≤ v` after a cell has moved from row `e` to row `e'`. -/
def nextU (u v e' : ℤ) : ℤ := if u = v then e' else if e' = v then u else e'
def nextV (u v e' e : ℤ) : ℤ := if u = v then e else if e' = v then e else v

/-- From the column `c` on, the rows `u < s ≤ v` gain, until the next pair. -/
def sweepS (F : Frame) (a : Option ℤ) : List (ℤ × ℤ × ℤ) → ℤ → ℤ → ℤ → Steps (List Band)
  | [], _, _, _ => do
    tick
    return []
  | m :: ms, c, u, v => do
    tick
    let r ← sweepS F a ms (m.1 + 1) (nextU u v m.2.1) (nextV u v m.2.1 m.2.2)
    match F.strip a c m.1 u v with
    | none => return r
    | some b => return b :: r

def shortBuildS (O : StripOps τ) (n : ℕ) (F : Frame) (w : Win) (pts : List Point) : Steps (Whole τ) := do
  tick
  let Z ← mapL F.point pts
  let t ← O.build (size n) F.X F.Y lowS (highS F) Z
  return ⟨w.a, t.1⟩

def shortReadS (O : StripOps τ) (F : Frame) (s : Whole τ) (i j : ℤ) : Steps ℤ := do
  tick
  O.read s.strip (F.key (F.clamp i)) (F.key (F.clamp j) - F.X)

def shortEventS (O : StripOps τ) (F : Frame) (s : Whole τ) (z : Point) (add : Bool) : Steps (Whole τ × Whole τ × List Band) := do
  tick
  let t ← O.toggle s.strip (F.point z)
  let mv ← mapL (fun m : ℤ × ℤ × ℤ => if add then m else (m.1, m.2.2, m.2.1)) t.2.1
  let k ← lenL mv
  let A ← ofPair (msort (fun a b => decide (a.2.2 ≤ b.2.2)) k mv)
  let B ← ofPair (msort (fun a b => decide (a.2.1 ≤ b.2.1)) k mv)
  let ms ← pairS A B
  let o ← sweepS F s.a ms (-F.X) 0 0
  return (s, { s with strip := t.1 }, o)

end K9

/-- The legs of one layer, from part 7. The operations know the strip, the bound `n` for its values and its width, and `T`. -/
def legOps {σ : Type} (O : SideOps σ) (T n : ℕ) (l r : ℤ) : LegOps (K9.Face σ) :=
  let F := K9.frame n l r
  ⟨fun _ => K9.legBuildS O T n F, K9.legFrontS O F, K9.legBackS O F, fun s z _ => K9.legEventS O F s z⟩

/-- A short window, from part 5. -/
def shortOps {τ : Type} (O : StripOps τ) (n : ℕ) (l r : ℤ) : ShortOps (K9.Whole τ) :=
  let F := K9.frame n l r
  ⟨K9.shortBuildS O n F, K9.shortReadS O F, K9.shortEventS O F⟩

end DynLIS.CubeBlock
