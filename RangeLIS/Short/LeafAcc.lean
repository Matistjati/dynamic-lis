import RangeLIS.Short.ClaimsParts

/-!
# Leaf units, part 1: what is kept of the change of one matrix (definitions only)

**Paper (short proof):** `lem:small`, `lem:prices`, `lem:signed`, `lem:history`.

| words of the text | here |
|---|---|
| "each event on a term changes its scores by one patch; its description by signed rectangles is stored" | `Acc`: for the events since the last save the exact tests, one for each event (`tests`), and all signed rectangles (`rects`) |
| "`k` stored comparisons give a screen with `≲ k` flags" (lem:history) | `sideOf`: `sumScreen` of the tests |
| "`finish`: `lem:signed` prepares the exact test of the whole change" | `Acc.close` |
| "the patch of an event on an ordinary term, by its products" | `cutsT`: the products of the event (as in `ordEventT` of `Curve/BDefs.lean`); their column ends cut the ends of the term into slots, and in one slot the patch is one interval of sites (`slotsT`) |
| "the intervals of an event for each pivot" | `legCutsA`, `legCutsC`; the pivots get the numbers `1 … W` |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps
open RangeLIS.Curve (Entry Rect rectsT sumScreen BoxTest Shift)
open RangeLIS.Curve.Little (Kit Site Ordi Lay LayVer)
open RangeLIS.BelowHalf (Term)
open RangeLIS.BelowHalf.Piece (rects rectOf)
open RangeLIS.BelowHalf.Store (Mask)

variable {σs σl : Type}

/-! ### One matrix -/

structure Acc where
  tests : List BoxTest
  rects : List Rect
  flat : Option BoxTest

/-- No event since the save. -/
def Acc.none : Acc := ⟨[], [], Option.none⟩

/-- One event more, with its signed rectangles; rows `r₀ … r₁`, columns `c₀ … c₁`. -/
def Acc.push (a : Acc) (r₀ r₁ c₀ c₁ : ℤ) (rs : List Rect) : Steps Acc := do
  let A ← rectsT r₀ r₁ c₀ c₁ rs
  let l ← appendL rs a.rects
  return ⟨A.testT :: a.tests, l, Option.none⟩

/-- `finish`. -/
def Acc.close (a : Acc) (r₀ r₁ c₀ c₁ : ℤ) : Steps Acc := do
  let A ← rectsT r₀ r₁ c₀ c₁ a.rects
  return ⟨a.tests, a.rects, some A.testT⟩

/-- The helper with the readers of both dates. -/
def sideOf (old new : Entry) (a : Acc) : Side := ⟨old, new, sumScreen a.tests, a.flat.getD fun _ => return some 0⟩

/-! ### The rectangles of an event on an ordinary term -/

/-- One slot `c … c' - 1` between two neighbours of the sorted list; `e`: the sign. -/
def slotsT (D : Mask) (e : ℤ) : List ℤ → Steps (List Rect)
  | [] => do tick; return []
  | [_] => do tick; return []
  | c :: c' :: l => do
    tick
    let r ← slotsT D e (c' :: l)
    if c < c' then
      let x ← D.cols.ends c
      if x.1 < x.2 then return (⟨x.1, x.2 - 1, c, c' - 1⟩, e) :: r else return r
    else return r

/-- The patch of the event `(up, z)` on the term, as disjoint signed rectangles; `o`: the term before the event. -/
def cutsT (K : Kit σs σl) (q : Site) (o : Ordi σs) (up : Bool) (z : WaveLIS.Point) : Steps (List Rect) := do
  let v ← o.log.top
  match v with
  | none => return []
  | some v => do
    let r ← (K.shorts q.spot).event v.st z up
    let rs ← rects (fun k b => return rectOf o.t z.2 k b) 0 r.2.2
    let D ← Mask.build q.n o.t.l o.t.h o.t.v o.t.w rs
    let us ← mapL (fun r : BelowHalf.Store.Rect => r.u) rs
    let vs ← mapL (fun r : BelowHalf.Store.Rect => r.v) rs
    let l ← appendL us vs
    let s ← sortT (fun x y : ℤ => decide (x ≤ y)) (o.t.v :: (o.t.w + 1) :: l)
    slotsT D (BelowHalf.Dual.sign up) s
where
  sortT := @RangeLIS.Curve.sortT ℤ

/-! ### The rectangles of an event on the legs of a layer -/

/-- `(pivot, first site, last site, ±1)`, first leg. -/
def legCutsA (V : List Shift) : Steps (List Rect) := mapL (fun v : Shift => ((⟨v.2.1, v.2.2.1, v.1 + 1, v.1 + 1⟩, v.2.2.2) : Rect)) V
/-- `(pivot, first end, last end, ±1)`, second leg. -/
def legCutsC (V : List Shift) : Steps (List Rect) := mapL (fun v : Shift => ((⟨v.1 + 1, v.1 + 1, v.2.1, v.2.2.1⟩, v.2.2.2) : Rect)) V

/-- All layers of a high term `t` after an event: their new versions, and the accumulators. -/
def laysPushT (t : Term) : List Lay → List (LayVer σl) → List (Acc × Acc) → Steps (List (Acc × Acc))
  | l :: B, v :: V, a :: G => do
    tick
    let A ← legCutsA v.VA
    let x ← a.1.push t.l t.h 1 l.ps.size A
    let C ← legCutsC v.VC
    let y ← a.2.push 1 l.ps.size t.v t.w C
    let r ← laysPushT t B V G
    return (x, y) :: r
  | _, _, _ => do tick; return []

/-- `finish` for all layers. -/
def laysCloseT (t : Term) : List Lay → List (Acc × Acc) → Steps (List (Acc × Acc))
  | l :: B, a :: G => do
    tick
    let x ← a.1.close t.l t.h 1 l.ps.size
    let y ← a.2.close 1 l.ps.size t.v t.w
    let r ← laysCloseT t B G
    return (x, y) :: r
  | _, _ => do tick; return []

end RangeLIS.Short.Leaf
