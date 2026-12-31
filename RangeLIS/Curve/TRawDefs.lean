import RangeLIS.Curve.RIndexDefs
import RangeLIS.Curve.RJointDefs
import RangeLIS.Curve.TEndDefs
import RangeLIS.BelowHalf.SelGridDefs
import RangeLIS.CubeBlock.SnapDefs

/-!
# T1, static raw scores: the programs (definitions only)

**Paper:** `lem:static-index`.

Source: T1 "Static raw scores", and the first paragraph of T3.  Statements: `TRawStatements.lean`.

| text | here |
|---|---|
| "Use heights compressed to `ρ(s) = #{c : d < c₂ ≤ s}`.  Move point slots to the right by `m+1`, without changing their order.  As sources take `(m-i, i)` for `0 ≤ i ≤ m`. … using a terminal to the right with height `ρ(z)`" | `rankT`, `rankedT`, `sourcesT`, `transferT`, `Transfer.readT` |
| "One may use an arbitrary terminal slot cut by moving it with the point slots." | the argument `s` of `readT` |
| "In the first row the score changes only at occupied heights.  For adjacent rows … is zero unless `x` is occupied.  Then it … starts at `-1` at `z = x`, and is nondecreasing … Find its last `-1` by bisection." | `stripsT` (first row), `dropsT` (rows), `triangleT` |
| "One can subtract two such descriptions" | `changeT` |
| "At `j₀ = min Z` the function `T(x, j₀)` has at most `V` unit drops.  Enumerate these steps by bisections. … Retain the last row of each tied run." | `crossT`: the beginnings of the runs of rows and the rectangles |
| "a shared restricted solver on any ordered nondecreasing input family" | `crossSelT`: paper 2, shared (`Sel.Tree.build`) with these runs |
| T3: "Prepare direct `A_v, C_v` by paper 2, static scores, using the old pivots as vertices.  For `A_v` use the turned grid … Use the shared restricted optimizer, with ordered starts as inputs, rows restricted to eligible pivots" | `legsReadT`, `fixedT`, which gives a `Fixed` |

**Difference against the text.**  The coordinates are doubled, points even and vertices odd, since the library's static scores want points and sources without a common coordinate.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Store (runs)
open RangeLIS.BelowHalf.Sel (Src Frame Tree)
open DynLIS.CubeBlock (snapOps)
open DynLIS.CubeBlock.K3 (first last)

/-! ### Direct reads of the transfer -/

/-- `ρ(s)`: how many members of the ordered array `K` are at most `s`. -/
def rankT (K : Array ℤ) (s : ℤ) : Steps ℤ := do
  let k ← last 0 ((K.size : ℤ) - 1) fun k => return decide (K.getD k.toNat 0 ≤ s)
  return k + 1

/-- The static scores, the slots and the heights of the points in order. -/
structure Transfer where
  snap : DynLIS.CubeBlock.K4.Snap
  slots : Array ℤ
  keys : Array ℤ

/-- The points in the order of their slots, the first one at the slot `u`, with the ranks of their heights. -/
def rankedT (K : Array ℤ) : ℤ → List Point → Steps (List Point)
  | _, [] => do tick; return []
  | u, c :: Z => do
    tick
    let h ← rankT K c.2
    let r ← rankedT K (u + 1) Z
    return (2 * u, 2 * h) :: r

/-- The sources `(u, i), (u-1, i+1), …, (0, i+u)`. -/
def sourcesT : ℕ → ℤ → Steps (List Point)
  | 0, i => do tick; return [(1, 2 * i + 1)]
  | u + 1, i => do
    tick
    let r ← sourcesT u (i + 1)
    return (2 * (u + 1) + 1, 2 * i + 1) :: r

/-- **The transfer of a slab from the list of its points**, in the order of the slots. -/
def transferT (Z : List Point) : Steps Transfer := do
  let m ← lenL Z
  let S ← mapL Prod.fst Z
  let H ← mapL Prod.snd Z
  let H' ← sortT (fun x y => decide (x ≤ y)) H
  let A ← toArrayL S
  let K ← toArrayL H'
  let G ← rankedT K (m + 1) Z
  let P ← sourcesT m 0
  let D ← snapOps.build (4 * m + 2) P G
  return ⟨D, A, K⟩

/-- `T(x, z)` for the points up to the slot `s`. -/
def Transfer.readT (A : Transfer) (x s z : ℤ) : Steps ℤ := do
  let i ← rankT A.keys x
  let u ← rankT A.slots s
  let j ← rankT A.keys z
  snapOps.read A.snap i.toNat (2 * (A.keys.size + u) + 1, 2 * j + 1)

/-! ### Signed rectangles -/

/-- The runs of the first row, each on all rows. -/
def stripsT (x₀ x₁ : ℤ) (R : List Piece) : Steps (List Rect) := mapL (fun r : Piece => ((⟨x₀, x₁, r.1, r.2.1⟩, r.2.2) : Rect)) R

/-- For each row of the list the columns `start x … w` where the score is less than in the row before, by bisection. -/
def dropsT (read : Entry) (x₁ z₁ : ℤ) (start : ℤ → ℤ) : List ℤ → Steps (List Rect)
  | [] => do tick; return []
  | x :: xs => do
    tick
    let w ← last (start x) z₁ fun z => do
      let u ← read (x - 1) z
      let v ← read x z
      return decide (v < u)
    let r ← dropsT read x₁ z₁ start xs
    return (⟨x, x₁, start x, w⟩, -1) :: r

/-- **The transfer on `d ≤ x ≤ z ≤ e` with its description by signed rectangles**, zero for `x > z`; `b`: the last slot. -/
def triangleT (Z : List Point) (b d e : ℤ) : Steps (Transfer × List Rect) := do
  let A ← transferT Z
  let R ← runs (A.readT d b) e d
  let s ← stripsT d e R
  let xs ← mapL Prod.snd Z
  let r ← dropsT (fun x z => A.readT x b z) e e id xs
  let L ← appendL s r
  return (A, L)

/-- The index of the difference of two descriptions, `L'` minus `L`. -/
def changeT (d e : ℤ) (L' L : List Rect) : Steps RectIndex := do
  let M ← mapL (fun x : Rect => ((x.1, -x.2) : Rect)) L
  let R ← appendL L' M
  rectsT d e d e R

/-- **A crossing with a direct oracle**: the first rows of the tied runs, without the very first one, and the signed rectangles. -/
def crossT (read : Entry) (x₀ x₁ z₀ z₁ : ℤ) : Steps (List ℤ × List Rect) := do
  let R ← runs (read x₀) z₁ z₀
  let s ← stripsT x₀ x₁ R
  let C ← runs (fun x => read x z₀) x₁ x₀
  let xs ← mapL Prod.fst C
  tick
  let r ← dropsT read x₁ z₁ (fun _ => z₀) xs.tail
  let L ← appendL s r
  return (xs.tail, L)

/-- The readers of a crossing: the inputs `f` with their lower clips `low`, and the raw scores. -/
def crossSrc (f : Entry) (low : ℤ → Steps ℤ) (read : Entry) (z₀ : ℤ) : Src := ⟨f, low, read, fun _ => return z₀⟩

/-- **The shared restricted solver of a crossing**, for the inputs `i₀ … i₁`. -/
def crossSelT (f : Entry) (low : ℤ → Steps ℤ) (read : Entry) (i₀ i₁ x₀ x₁ z₀ z₁ : ℤ) (xs : List ℤ) : Steps Tree :=
  Tree.build (crossSrc f low read z₀) ⟨i₀, i₁, x₀, x₁, z₁⟩ xs

/-! ### One layer at one date -/

/-- The static scores of both legs of a layer: `A` in the turned grid. -/
structure LegReads where
  A : DynLIS.CubeBlock.K4.Snap
  C : DynLIS.CubeBlock.K4.Snap

/-- The list in the opposite order, before `r`. -/
def revT {α : Type} : List α → List α → Steps (List α)
  | [], r => do tick; return r
  | c :: L, r => do
    tick
    revT L (c :: r)

/-- Both legs of the pivots `ps`, for the points `Z` of the slab `(a, b]` with heights in `(d, e]`. -/
def legsReadT (a b d e : ℤ) (Z ps : List Point) : Steps LegReads := do
  let N := (2 * (b - a) + 2 * (e - d) + 2).toNat
  let G ← mapL (fun c : Point => ((2 * (c.1 - a), 2 * (c.2 - d)) : Point)) Z
  let P ← mapL (fun v : Point => ((2 * (v.1 - a) + 1, 2 * (v.2 - d) + 1) : Point)) ps
  let C ← snapOps.build N P G
  let Z' ← revT Z []
  let G' ← mapL (fun c : Point => ((2 * (b - c.1) + 2, 2 * (e - c.2) + 2) : Point)) Z'
  let ps' ← revT ps []
  let P' ← mapL (fun v : Point => ((2 * (b - v.1) + 1, 2 * (e - v.2) + 1) : Point)) ps'
  let A ← snapOps.build N P' G'
  return ⟨A, C⟩

/-- `A(x, p)`, the score from `(a, x)` to the pivot number `p` of `r`. -/
def LegReads.readA (S : LegReads) (a b e : ℤ) (r : ℕ) (x p : ℤ) : Steps ℤ := snapOps.read S.A (r - 1 - p.toNat) (2 * (b - a) + 1, 2 * (e - x) + 1)

/-- `C(p, j)`, the score from the pivot number `p` to `(b, j)`. -/
def LegReads.readC (S : LegReads) (a b d : ℤ) (p j : ℤ) : Steps ℤ := snapOps.read S.C p.toNat (2 * (b - a) + 1, 2 * (j - d) + 1)

/-- All numbers `k … k + m - 1`. -/
def countT : ℕ → ℤ → Steps (List ℤ)
  | 0, _ => do tick; return []
  | m + 1, k => do
    tick
    let r ← countT m (k + 1)
    return k :: r

/-- **T3, the solver of one layer at an endpoint of the life**: starts `x₀ … x₁`, terminals `z₀ … z₁`, the pivots `ps` in the order of their heights. -/
def fixedT (a b d e x₀ x₁ z₀ z₁ : ℤ) (Z ps : List Point) : Steps Fixed := do
  let R ← legsReadT a b d e Z ps
  let r ← lenL ps
  let P ← toArrayL ps
  let ht : ℤ → ℤ := fun p => (P.getD p.toNat (0, 0)).2
  let lo : ℤ → Steps ℤ := fun x => first 0 ((r : ℤ) - 1) fun p => return decide (x ≤ ht p)
  let hi : ℤ → Steps ℤ := fun j => last 0 ((r : ℤ) - 1) fun p => return decide (ht p ≤ j)
  let S : Src := ⟨R.readA a b e r, lo, R.readC a b d, fun p => return max z₀ (ht p)⟩
  let B : Frame := ⟨x₀, x₁, 0, (r : ℤ) - 1, z₁⟩
  let es ← countT (r - 1) 1
  let T ← Tree.build S B es
  return ⟨0, (r : ℤ) - 1, Nat.log 2 r + 1, lo, hi, fun x j l h => do
    let o ← T.read S B x j l h
    match o with
    | none => return (0, l)
    | some v => return (v.1, v.2.1)⟩

end RangeLIS.Curve
