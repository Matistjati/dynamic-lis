import RangeLIS.Curve.CTools
import RangeLIS.BelowHalf.PartBuild

/-!
# B2: the terms of one large crossing (program only)

**Paper:** `lem:cells`, `lem:terms`.

Source: B2, "At birth partition starts and terminals by the monotone quantities `T₀(x, μ)`, `T₀(μ, j)`.  Use `M` bins of equal width for `[0, V)` and for each `[2^h V, 2^{h+1} V)` … Combine all pairs with both values below `V` in a single low rectangle … Given `m` points one can construct them and list their spans in `≲ 1 + m`, by that lemma's scans".

The scans are those of the library (`crossS`, `entriesS`).  **Difference**: all bins have an integer width `w`, so the threshold is `M w` with `w = ⌊V p / (S M)⌋ + 1`, and `V p / S < M w ≤ V p / S + M`; the text has `⌈S V y⌉ = ⌈V p / S⌉`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point)
open RangeLIS.BelowHalf (crossS entriesS)

/-- `M = 256 L⁶`, from the stored `L`. -/
def binsOf (fx : Fix) : ℕ := 256 * fx.b ^ 6

/-- The width of the bins at a crossing with `p` records. -/
def widthOf (fx : Fix) (p : ℕ) : ℕ := fx.N.V * p / (fx.N.S * binsOf fx) + 1

def boxOf (t : BelowHalf.Term) : Box := ⟨t.l, t.h, t.v, t.w⟩

/-- `Tools.cut`. -/
def cutT (q : Plot) : Steps (List (Box × Bool × List Point)) := do
  let μ := q.dom.c₁
  let below ← filterL (fun z : Point => decide (z.2 ≤ μ)) q.pts
  let above ← filterL (fun z : Point => decide (μ < z.2)) q.pts
  let L ← crossS (binsOf q.fx) (widthOf q.fx q.p) q.dom.r₁ μ q.dom.c₂ below above
  let E ← entriesS q.pts 0 L
  mapL (fun e : BelowHalf.Entry => (boxOf e.term, e.term.kind.isHigh, e.pts)) E

end RangeLIS.Curve.Ind.Logs
