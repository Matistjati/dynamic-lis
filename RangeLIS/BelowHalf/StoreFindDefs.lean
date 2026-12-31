module

public import RangeLIS.BelowHalf.StoreDefs

/-!
# Part 3, stores: threshold searches and masks, programs (definitions only)

Contracts: `StoreContracts.lean`.

**Searches.** `both`: where a test that stays true and a test that stays false both hold. `around`: the ends of an interval of which one member is
known. `runs`: the maximal intervals on which a monotone function is constant. `write`: put a monotone function into a store, one
interval of equal values at a time. `gains`: the arguments whose maximum one edit changes, from the extreme winners of the higher state and
the ends of the mask.

**A mask** is given by rectangles, rows `[a, b)` times columns `[u, v)`. The directory of one axis (`Dir`) keeps four functions of the row in the
stores of `CubeBlock/StoreMap.lean`, each of the form "least `w` among the pairs `(p, w)` with `p ≤ z`" (`cut`):

| kept | pairs `(p, w)` | read at | gives |
|---|---|---|---|
| `lo` | `(a, u)` | `z` | the lower end, from the rectangles that begin at or before `z` |
| `up` | `(1 - b, -v)` | `-z` | the upper end, from those that end after `z` |
| `past` | `(a, -b)` | `z` | the last nonempty row up to `z` |
| `next` | `(1 - b, a)` | `-z` | the first nonempty row from `z` on |

No order of the rectangles is needed, and no heap. A `Clip` restricts both axes for one name: `s … e` are the rows whose slice reaches the columns.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock
open DynLIS.CubeBlock.K3 (first last)

/-! ### Searches -/

/-- The first place where `p` is true and the last one where `q` is; between them both are. -/
def both (lo hi : ℤ) (p q : ℤ → Steps Bool) : Steps (ℤ × ℤ) := do
  let x ← first lo hi p
  let y ← last lo hi q
  return (x, y)

/-- The ends of the interval where `p` is true; `m` is one of its members. -/
def around (lo hi m : ℤ) (p : ℤ → Steps Bool) : Steps (ℤ × ℤ) := do
  let x ← first lo m p
  let y ← last m hi p
  return (x, y)

/-- The maximal intervals of `lo … hi` on which `g` is constant, with their values. -/
def runs (g : ℤ → Steps ℤ) (hi lo : ℤ) : Steps (List (ℤ × ℤ × ℤ)) := do
  tick
  if h : lo ≤ hi then
    let v ← g lo
    let e ← last lo hi fun i => do
      let w ← g i
      return decide (w = v)
    let r ← runs g hi (max lo e + 1)
    return (lo, max lo e, v) :: r
  else return []
termination_by (hi + 1 - lo).toNat
decreasing_by omega

/-- Set every interval of the list to its value. -/
def setAll (C : Cold) : Vec → List (ℤ × ℤ × ℤ) → Steps Vec
  | v, [] => do tick; return v
  | v, r :: rs => do
    tick
    let v' ← v.set C r.1 r.2.1 r.2.2
    setAll C v' rs

/-- On `l … h` the store becomes `g`. -/
def write (C : Cold) (v : Vec) (l h : ℤ) (g : ℤ → Steps ℤ) : Steps Vec := do
  let r ← runs g h l
  setAll C v r

/-- The arguments whose maximum changes. `ext`: the least and the greatest best site of the higher state; `ends`: the slice of the mask. -/
def gains (lo hi : ℤ) (ext ends : ℤ → Steps (ℤ × ℤ)) : Steps (ℤ × ℤ) :=
  both lo hi
    (fun j => do let w ← ext j; let e ← ends j; return decide (e.1 ≤ w.1))
    (fun j => do let w ← ext j; let e ← ends j; return decide (w.2 < e.2))

/-! ### Masks -/

/-- The rows `[a, b)` and the columns `[u, v)`. -/
structure Rect where
  a : ℤ
  b : ℤ
  u : ℤ
  v : ℤ

/-- From `p` on, the least of the present value and `w`, in a store on `-n … n` whose function never increases. -/
def cut (n : ℕ) (m : SegMap) (p w : ℤ) : Steps SegMap := do
  let e ← last p n fun i => do
    let x ← m.get i
    return decide (w < x)
  if p ≤ e then m.set p e w else return m

/-- One axis of a mask. -/
structure Dir where
  lo : SegMap
  up : SegMap
  past : SegMap
  next : SegMap

namespace Dir

/-- No rectangle yet; the columns are in `[L, U)`. -/
def empty (n : ℕ) (L U : ℤ) : Steps Dir := do
  let x ← SegMap.const n U
  let y ← SegMap.const n (-L)
  let z ← SegMap.const n n
  let w ← SegMap.const n (n + 1)
  return ⟨x, y, z, w⟩

def put (n : ℕ) (D : Dir) (r : Rect) : Steps Dir := do
  if r.a < r.b ∧ r.u < r.v then
    let x ← cut n D.lo r.a r.u
    let y ← cut n D.up (1 - r.b) (-r.v)
    let z ← cut n D.past r.a (-r.b)
    let w ← cut n D.next (1 - r.b) r.a
    return ⟨x, y, z, w⟩
  else return D

def putAll (n : ℕ) : Dir → List Rect → Steps Dir
  | D, [] => do tick; return D
  | D, r :: rs => do
    tick
    let D' ← D.put n r
    putAll n D' rs

/-- The slice of row `z`: `[x, y)`. -/
def ends (D : Dir) (z : ℤ) : Steps (ℤ × ℤ) := do
  let x ← D.lo.get z
  let y ← D.up.get (-z)
  return (x, max x (-y))

/-- The first row from `z` on whose slice is not empty; above all rows if there is none. -/
def succ (D : Dir) (z : ℤ) : Steps ℤ := do
  let x ← D.next.get (-z)
  return max z x

/-- The last row up to `z` whose slice is not empty; below all rows if there is none. -/
def pred (D : Dir) (z : ℤ) : Steps ℤ := do
  let x ← D.past.get z
  return min z (-x - 1)

end Dir

/-- A mask, by rows and by columns. -/
structure Mask where
  rows : Dir
  cols : Dir

/-- The mask of the rectangles, in rows `R … R'` and columns `L … L'`. -/
def Mask.build (n : ℕ) (R R' L L' : ℤ) (rs : List Rect) : Steps Mask := do
  let D ← Dir.empty n L (L' + 1)
  let D' ← D.putAll n rs
  let ts ← mapL (fun r : Rect => ⟨r.u, r.v, r.a, r.b⟩) rs
  let E ← Dir.empty n R (R' + 1)
  let E' ← E.putAll n ts
  return ⟨D', E'⟩

/-! ### Restriction of both axes -/

/-- The rows `p … q` and the columns `c … d`; `s … e` are the rows among them that can meet the columns. -/
structure Clip where
  p : ℤ
  q : ℤ
  c : ℤ
  d : ℤ
  s : ℤ
  e : ℤ

def Clip.make (D : Dir) (p q c d : ℤ) : Steps Clip := do
  let r ← both p q
    (fun z => do let x ← D.ends z; return decide (x.1 ≤ d))
    (fun z => do let x ← D.ends z; return decide (c < x.2))
  return ⟨p, q, c, d, r.1, r.2⟩

/-- The slice within the columns `c … d`. -/
def Clip.ends (K : Clip) (D : Dir) (z : ℤ) : Steps (ℤ × ℤ) := do
  let x ← D.ends z
  return (min (max x.1 K.c) (K.d + 1), min (max x.2 K.c) (K.d + 1))

/-- The first and the last row in `l … h` whose restricted slice is not empty; the first above the last if there is none. -/
def Clip.hull (K : Clip) (D : Dir) (l h : ℤ) : Steps (ℤ × ℤ) := do
  if max l K.s ≤ min h K.e then
    let x ← D.succ (max l K.s)
    let y ← D.pred (min h K.e)
    return (x, y)
  else return (h + 1, h)

end RangeLIS.BelowHalf.Store
