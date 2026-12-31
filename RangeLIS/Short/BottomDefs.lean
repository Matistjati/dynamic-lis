import RangeLIS.Short.ClaimsParts
import RangeLIS.Short.LegRectsDefs

/-!
# Bottom units, part 1: the program

**Paper (short proof):** `sec:sizes`, `lem:units` (a), `lem:static-index` (b), `lem:signed`.

| words of the text | here |
|---|---|
| "a *bottom unit*: … After each event all its legs are computed anew" (lem:static-index) | `BSt.event`: the points are kept in the order of their slots (`editT`), then `legRectsT` |
| "and the old ones are kept from the last save" | `BSt.old`; `renew` makes the present legs the old ones |
| "The difference of present and saved legs is a sum of signed rectangles; `Lemma signed` gives an exact test, and so the screen" | `BSt.idx`: `rectsT` for the present rectangles and the negated old ones, `sumScreen` of its one test |
| "the legs, extended" (eq:steep) | `steepRead`: below the height of the source `-Ω (p₂ - z)` |

`finish` does nothing: present legs are always read directly.  Without sources there is nothing to do.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Entry Rect RectIndex rectsT sumScreen BoxTest)
open DynLIS.CubeBlock.K4 (Snap)
open RangeLIS.Short.LegRects (legRectsT legRead)

/-- Insert by the slot; every member that is passed costs a step. -/
def putT (c : PaperText.Below.Pt) : List PaperText.Below.Pt → Steps (List PaperText.Below.Pt)
  | [] => do tick; return [c]
  | c' :: l => do
    tick
    if c.1 ≤ c'.1 then return c :: c' :: l else
      let r ← putT c l
      return c' :: r

/-- Remove. -/
def dropT (c : PaperText.Below.Pt) : List PaperText.Below.Pt → Steps (List PaperText.Below.Pt)
  | [] => do tick; return []
  | c' :: l => do
    tick
    if c' = c then return l else
      let r ← dropT c l
      return c' :: r

/-- The list after an event. -/
def editT (v : Ev) (Z : List PaperText.Below.Pt) : Steps (List PaperText.Below.Pt) := if v.ins then putT v.c Z else dropT v.c Z

/-- The state: what was given, the points, the sources as an array with their number, the present and the saved legs with their rectangles, and the index of the difference (none: no event since the save). -/
structure BSt where
  G : Given
  Z : List PaperText.Below.Pt
  src : Array PaperText.Below.Pt
  p : ℕ
  cur : Snap × List Rect
  old : Snap × List Rect
  idx : Option RectIndex

def birthT (G : Given) : Steps (Option BSt) := match G.src with
  | [] => return none
  | _ :: _ => do
    let A ← toArrayL G.src
    let p ← lenL G.src
    let r ← legRectsT G.Z G.src G.I.a G.I.b G.I.d G.I.e G.i₀
    return some ⟨G, G.Z, A, p, r, r, none⟩

/-- An event: all legs anew, and the index of present minus saved. -/
def BSt.event (s : BSt) (v : Ev) : Steps BSt := do
  let Z ← editT v s.Z
  let r ← legRectsT Z s.G.src s.G.I.a s.G.I.b s.G.I.d s.G.I.e s.G.i₀
  let o ← mapL (fun x : Rect => (x.1, -x.2)) s.old.2
  let l ← appendL r.2 o
  let A ← rectsT s.G.i₀ (s.G.i₀ + s.p - 1) s.G.I.d s.G.I.e l
  return { s with Z := Z, cur := r, idx := some A }

def actT (s : Option BSt) (c : Cmd) : Steps (Option BSt) := match s, c with
  | some s, .event v => do
    let s' ← s.event v
    return some s'
  | some s, .renew => return some { s with old := s.cur, idx := none }
  | s, _ => return s

/-- An extended leg. -/
def BSt.steepRead (s : BSt) (R : Snap) : Entry := fun i z => do
  tick
  let h := (s.src.getD (i - s.G.i₀).toNat (0, 0)).2
  if h ≤ z then legRead R s.p s.G.I.a s.G.I.b s.G.I.d s.G.i₀ i z else return -Om s.G.sd.n * (h - z)

def BSt.tests (s : BSt) : List BoxTest := match s.idx with
  | none => []
  | some A => [A.testT]

def BSt.side (s : BSt) : Side := ⟨s.steepRead s.old.1, s.steepRead s.cur.1, sumScreen s.tests, s.tests.headD fun _ => return some 0⟩

/-- **The bottom unit.** -/
def bottom : SMaker where
  State := Option BSt
  birth := birthT
  act s _ c := actT s c
  side s := match s with
    | none => idleSide
    | some s => s.side

end RangeLIS.Short.Bottom
