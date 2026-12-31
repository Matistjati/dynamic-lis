import RangeLIS.Curve.THValues
import RangeLIS.Curve.PCellKit
import RangeLIS.Curve.BHighBirth

/-!
# One layer of a large high cell: the edge trees and the solvers of T3 (invariants)

**Paper:** `lem:endpoints`.

Programs: `PCellBirth.lean`, `PCellMove.lean`.

| text | here |
|---|---|
| T2, "at an adoption `v` store a tree": the four trees of a layer | `Layer.TreesGood`: version `i` of `Layer.trees` has the date `tms i` and the trees of T2 for the legs as they are read at `tms i` |
| B2, the pivots of a layer; "Restrict to pivots below or at the terminal" | `LayGood`: decreasing slots, increasing heights, the eligible intervals `x₀ … z₁` |
| T3, "static scores with the old vertices" | `StayGood`: the solver for the legs through the points `Z` |
| the profiles at the adoptions (`Flank.Good.score`, for both legs, with the slope) | `Layer.LegsRead`, a hypothesis here |

`tms`: the dates of the adoptions of the cell, as in `Flank.Good`: number `0` is the birth, number `i ≤ size` has come.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker}

/-- **The pivots of one layer** in the box `z` of a group with the slab `(a, b]`; `n`: the bound for all lengths. -/
structure LayGood (l : Lay) (a b : ℤ) (z : Box) (n : ℕ) : Prop where
  some : 0 < l.ps.size
  few : l.ps.size ≤ n
  strict : l.ps.toList.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2
  inside : ∀ p ∈ l.ps.toList, (a ≤ p.1 ∧ p.1 ≤ b) ∧ z.r₁ < p.2 ∧ p.2 ≤ z.c₂
  first : ∀ s p, 0 ≤ p → p ≤ l.last → (ends z false s ≤ l.ht p ↔ l.end_ false s ≤ p) ∧ (l.ht p ≤ ends z true s ↔ p ≤ l.end_ true s)
  bounds : ∀ s, 0 ≤ l.end_ false s ∧ l.end_ true s ≤ l.last

/-- The two legs through the points `Z`, extended with the slope `Λ` (R5). -/
def legA (l : Lay) (Z : List Point) (a Λ : ℤ) : Mat := legFirst Z a l.pt Λ
def legC (l : Lay) (Z : List Point) (b Λ : ℤ) : Mat := legSecond Z b l.pt Λ

/-- **T3**: `F` is the solver of the layer `l` for the points `Z`, at the price `κ`. -/
def StayGood (F : Fixed) (l : Lay) (a b : ℤ) (z : Box) (Λ : ℤ) (Z : List Point) (κ n : ℕ) : Prop :=
  (F.p₀ = 0 ∧ F.p₁ = l.last) ∧ F.Good l.ht z.r₁ z.r₂ z.c₁ z.c₂ (legA l Z a Λ) (legC l Z b Λ) κ n

/-- **The trees of T2 at the adoptions.** -/
structure Layer.TreesGood (L : Layer A) (fx : Fix) (z : Box) (tms : ℕ → ℕ) : Prop where
  size : L.one.log.size = L.trees.size ∧ L.two.log.size = L.trees.size
  one : ∃ ver, L.one.log.Is fx.sd.n tms ver
  two : ∃ ver, L.two.log.Is fx.sd.n tms ver
  trees : ∃ ver, L.trees.Is fx.sd.n tms ver ∧ ∀ i ≤ L.trees.size, ∀ a s, (ver i).at_ a s = (edgeOf z L.lay (L.readA fx (tms i)) (L.readC fx (tms i)) a s).val

/-- **The profiles of both legs at the adoption number `i`** are the scores through the points `Z` of the span at that date: `Flank.Good.score` for the last cut, with the slope. -/
structure Layer.LegsRead (L : Layer A) (fx : Fix) (z : Box) (s : ℕ) (Z : List Point) (κ : ℕ) : Prop where
  first : (L.readA fx s).Reads (full z.r₁ z.r₂ 0 L.lay.last) (legA L.lay Z fx.I.a (slope fx)) κ
  last : (L.readC fx s).Reads (full 0 L.lay.last z.c₁ z.c₂) (legC L.lay Z fx.I.b (slope fx)) κ

end RangeLIS.Curve.Ind.Tall
