import RangeLIS.Curve.TLegReads
import RangeLIS.Curve.TCrossGood

/-!
# Static scores of sources (lem:static-index (b)), part 1: the program

**Paper (short proof):** `lem:static-index` (b).

| Text | Lean |
|---|---|
| "`v_1,…,v_p` an antichain of vertices of the closed slab with heights `h_- ≤ h_1 < … < h_p ≤ h_+`" | `ps` with `Sources ps a b c₀ c₁`: higher and *not further east*; equal slots are allowed |
| "`F_i(z) = ch(v_i,(b,z))` … extended by `0` to `z < h_i`" | `leg Z b ps i₀`; the names are `i₀, i₀+1, …` |
| "\Cref{lem:static-scores} gives the scores" | `scoresT`, `legRead` |
| "the difference `F_i - F_{i-1}`" | `diffT` |
| "We find all steps by binary search on the falling and on the rising part" | `runs` on `[h_{i-1}, h_i]` and on `[h_i, h_+]` |
| "A step by `±1` of row `i` minus row `i-1` at the end `z` is the signed rectangle `[i,p]×[z,h_+]`" | `stepsT` |

**Difference.** The statement is a little stronger than the text: two sources may have the same slot (`Life.Right` in `ClaimsGood.lean` needs this).  Static scores want an antichain without a slot or a height of a point, so `scoresT` gives new slots: a slot `x` becomes `(p+1) x` for points, and `(p+1) x + k` with different `k = p, …, 1` for the sources.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LegRects

open RangeLIS.Steps
open WaveLIS (Point)
open RangeLIS.Curve (Rect Piece Entry)
open DynLIS.CubeBlock (snapOps)
open RangeLIS.BelowHalf.Store (runs)

/-- The steps of a function that is given by its runs; `v`: the value before the first run.  A step at `x` is the rectangle `[i, i₁] × [x, c₁]`. -/
def stepsT (i i₁ c₁ : ℤ) : ℤ → List Piece → Steps (List Rect)
  | _, [] => do tick; return []
  | v, x :: R => do
    tick
    let r ← stepsT i i₁ c₁ x.2.2 R
    if x.2.2 = v then return r else return (⟨i, i₁, x.1, c₁⟩, x.2.2 - v) :: r

/-- `F_i(z) - F_{i-1}(z)` for `h_{i-1} ≤ z`; `h = h_i`. -/
def diffT (read : Entry) (i h z : ℤ) : Steps ℤ := do
  let v ← read (i - 1) z
  if z < h then return -v else
    let w ← read i z
    return w - v

/-- The rows from `i` on, whose heights are in the list; `h'`: the height of the row `i - 1`. -/
def rowsT (read : Entry) (i₁ c₁ : ℤ) : ℤ → ℤ → List ℤ → Steps (List Rect)
  | _, _, [] => do tick; return []
  | i, h', h :: hs => do
    tick
    let A ← runs (diffT read i h) h h'
    let s ← stepsT i i₁ c₁ 0 A
    let v ← diffT read i h h
    let B ← runs (diffT read i h) c₁ h
    let t ← stepsT i i₁ c₁ v B
    let r ← rowsT read i₁ c₁ (i + 1) h hs
    let u ← appendL t r
    appendL s u

/-- All rows: the first one is compared with `0`. -/
def famT (read : Entry) (i₀ i₁ c₁ : ℤ) : List ℤ → Steps (List Rect)
  | [] => do tick; return []
  | h :: hs => do
    let B ← runs (read i₀) c₁ h
    let t ← stepsT i₀ i₁ c₁ 0 B
    let r ← rowsT read i₁ c₁ (i₀ + 1) h hs
    appendL t r

/-- The sources with new slots `w (x - a) + k`, `w (x - a) + k - 1`, …, and odd heights. -/
def srcsT (w a c₀ : ℤ) : ℤ → List Point → Steps (List Point)
  | _, [] => do tick; return []
  | k, v :: ps => do
    tick
    let r ← srcsT w a c₀ (k - 1) ps
    return (w * (v.1 - a) + k, 2 * (v.2 - c₀) + 1) :: r

/-- The static scores from the sources, in the new coordinates. -/
def scoresT (Z ps : List Point) (a b c₀ c₁ : ℤ) : Steps DynLIS.CubeBlock.K4.Snap := do
  let p ← lenL ps
  let w : ℤ := p + 1
  let G ← mapL (fun c : Point => ((w * (c.1 - a), 2 * (c.2 - c₀)) : Point)) Z
  let P ← srcsT w a c₀ p ps
  snapOps.build (w * (b - a) + p + 2 * (c₁ - c₀) + 1).toNat P G

/-- The scores `F_i(z)`, `h_i ≤ z`, read from the static scores; `p`: the number of sources. -/
def legRead (R : DynLIS.CubeBlock.K4.Snap) (p : ℕ) (a b c₀ i₀ : ℤ) : Entry := fun i z => snapOps.read R (i - i₀).toNat ((p + 1) * (b - a) + p, 2 * (z - c₀) + 1)

/-- **lem:static-index (b)**: the static scores of the sources `ps`, with the names `i₀, i₀ + 1, …`, and their description by signed rectangles.  Slab `(a, b]`, heights `c₀ … c₁`. -/
def legRectsT (Z ps : List Point) (a b c₀ c₁ i₀ : ℤ) : Steps (DynLIS.CubeBlock.K4.Snap × List Rect) := do
  let R ← scoresT Z ps a b c₀ c₁
  let p ← lenL ps
  let hs ← mapL Prod.snd ps
  let L ← famT (legRead R p a b c₀ i₀) i₀ (i₀ + p - 1) c₁ hs
  return (R, L)

end RangeLIS.Short.LegRects
