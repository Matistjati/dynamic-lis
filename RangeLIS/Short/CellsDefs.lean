import RangeLIS.Short.ClaimsCross

/-!
# Short proof: the rectangles of a crossing unit (definitions only)

**Paper:** `lem:cells`, `sec:layers`, `sec:sizes`.

| words of the text | here |
|---|---|
| "We divide them by lem:cells with the threshold `V`", `V = 2 M S g x` | `crossS M (2 S g x)`: thresholds are `M` times the second number |
| "For each rectangle one more pass over the points of the node gives its span" | `cellOfT`: `ps` |
| "The number `χ_γ` selects the points of rank `1 + (χ_γ mod Λ)`, or none if there are more than `M m_*/Λ` of them", "each listed by increasing heights" | `layersS M χs ps` (paper 2) |
| the sites whose upper neighbour is the height of a point, and the last site (for lem:cold-desk) | `rowsT`: sort by heights, one pass |

An empty layer is not replaced by a copy: `Dense` counts it as a layer that misses, and lem:dense allows this ("We may leave the empty layers empty").
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf (crossS layersS band)
open DynLIS.CubeOuter.O2 (byKey)

/-- The sites `x ≤ X₁` such that `x + 1` is the height of a point of `ps` (all heights are above `X₀`), and `X₁`. -/
def rowsT (X₁ : ℤ) (ps : List PaperText.Below.Pt) : Steps (List ℤ) := do
  let m ← lenL ps
  let K ← ofPair (msort byKey m ps)
  let K ← filterL (fun q => decide (q.2 ≤ X₁)) K
  let r ← mapL (fun q : PaperText.Below.Pt => q.2 - 1) K
  appendL r [X₁]

/-- One rectangle with its span, its layers and its rows. -/
def cellOfT (M : ℕ) (χs : List ℕ) (Z : List PaperText.Below.Pt) (t : BelowHalf.Term) : Steps Cell := do
  let ps ← filterL (fun q => decide (t.l < q.2 ∧ q.2 ≤ t.w)) Z
  let m ← lenL ps
  let rows ← rowsT t.h ps
  if t.kind.isHigh then
    let r ← layersS M χs ps
    return ⟨⟨t.l, t.h, t.v, t.w⟩, some r.2, rows, m⟩
  else return ⟨⟨t.l, t.h, t.v, t.w⟩, none, rows, m⟩

/-- The rectangles for `M` bins and the threshold `M S'`. -/
def cellsWith (M S' : ℕ) (G : Given) : Steps (List Cell) := do
  let χs ← mapL id G.sd.χ.toList
  let below ← filterL (fun q => decide (G.I.d < q.2 ∧ q.2 ≤ G.mid)) G.Z
  let above ← filterL (fun q => decide (G.mid < q.2 ∧ q.2 ≤ G.I.e)) G.Z
  let ts ← crossS M S' G.I.d G.mid G.I.e below above
  stepsT (cellOfT M χs G.Z) ts

/-- **The rectangles of a crossing unit** (lem:cells, sec:layers). -/
def cells (G : Given) : Steps (List Cell) := cellsWith (Curve.Sample.bins G.sd.n) (2 * G.N.S * G.N.g * G.x) G

end RangeLIS.Short
