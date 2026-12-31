import RangeLIS.Curve.OFamily
import RangeLIS.Curve.PProg
import RangeLIS.Curve.RIndexDefs

/-!
# O2, recovering a current divider: the programs (definitions only)

**Paper:** `lem:divider`.

Source: O2.  Statements: `ODivStatements.lean`.

A **run list on `a … μ`** is a list of adjacent pieces `(l, r, c)` that covers `a … μ`.

* `Low.back`: "a second row of consecutive groups in the turned orientation, restricted to `(a, μ]`.  The turn maps the terminal at height `μ` to height zero and the start at `x ≤ μ` to terminal `μ - x`": a physical row (`Src`) with the one name `0` at the vertex `(-cut g, 0)`.
* `dividerT`: "Store the row's profiles at the opening with this **one** name. At any date `t` inside the period obtain the entire difference from `u` by P3 for this name on its full lines, one passage per group": all runs of `q_t - q_u` on `a … μ`.  It is `legT` of P3.
  **It is called on demand**: by an opening, a private crossing or a query, once for each of the two dates; never at an event.
* `minusT`, `gapT`: "Compute two such lists when necessary. Subtract them and coalesce."
* `inputRects`, `inputT`: "Formula (18) is linear in the difference on this domain, so use it on these intervals"; "By S4 these rectangles give a screen of `Q`".
* `firstRunsT`, `lowCrew`: "They give the initial corrections on ordered segments too"; the artificial row as a `Crew` of P4.

**Differences against the text.**
(1) The text writes the difference `δ` of the dividers as an initial value and signed unit suffix jumps, "at most `3k` intervals"; here every run of `δ` with a value `c ≠ 0` gives the two rectangles of (18) with the weight `c`: at most `2 (2k + 1)` rectangles, no unit intervals.
(2) The initial corrections on ordered segments are found by the ordered bisection `linesT` of H1 on the transposed screen; the text locates contained segments and at most four partial ones for every rectangle.  The price is the same, `≲ b + k` for `b` segments.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Pass (Row Desk Crew legT)
open RangeLIS.PaperText.Below (Pt Ev turn)

/-! ### The turned row -/

/-- **The row of the divider**: `g'` groups with the cuts `cut'` in the turned orientation (slots `s ↦ -s`, heights `x ↦ μ - x`), the turned array, and one name, the vertex `(cut' 0, 0)`, on the heights `0 … μ - a`. -/
def Low.back (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ) : Low.Src where
  g := g'
  cut := cut'
  d := 0
  e := Z.μ - Z.a
  n₁ := 0
  a _ := 0
  p _ := (cut' 0, 0)
  P := turn 0 Z.μ Z.P
  es := Z.es.map (Ev.turn 0 Z.μ)

namespace Low

variable {ν : Type}

/-! ### (19) -/

/-- Heights back to labels: `y ↦ μ - y`, and the list in the other order. -/
def turnRunsT (μ : ℤ) : List Piece → List Piece → Steps (List Piece)
  | [], A => do tick; return A
  | p :: L, A => do tick; turnRunsT μ L ((μ - p.2.1, μ - p.1, p.2.2) :: A)

/-- The last list. -/
def lastT : List Piece → List (List Piece) → Steps (List Piece)
  | A, [] => do tick; return A
  | _, B :: L => do tick; lastT B L

/-- **All runs of `q_t - q_u` on `a … μ`**: one passage for each group of the turned row.  The profile at the first cut is zero at both dates. -/
def dividerT (d : ℕ) (a μ : ℤ) (route : List (Desk ν)) : Steps (List Piece) := do
  let W ← legT d 0 0 (μ - a) route [(0, μ - a, 0)]
  let P ← lastT [] W
  turnRunsT μ P []

/-! ### The difference of two dividers -/

/-- The pieces of the difference of two functions given by pieces on the same interval. -/
def minusT : List Piece → List Piece → Steps (List Piece)
  | p :: L, p' :: L' => do
    tick
    if p.2.1 < p'.2.1 then
      let r ← minusT L ((p.2.1 + 1, p'.2.1, p'.2.2) :: L')
      return (p.1, p.2.1, p.2.2 - p'.2.2) :: r
    else if p'.2.1 < p.2.1 then
      let r ← minusT ((p'.2.1 + 1, p.2.1, p.2.2) :: L) L'
      return (p.1, p'.2.1, p.2.2 - p'.2.2) :: r
    else
      let r ← minusT L L'
      return (p.1, p.2.1, p.2.2 - p'.2.2) :: r
  | _, _ => do tick; return []
termination_by L L' => L.length + L'.length

/-- "Subtract them and coalesce": the runs of `q_t - q_s` from those of `q_t - q_u` (`A'`) and of `q_s - q_u` (`A`). -/
def gapT (A A' : List Piece) : Steps (List Piece) := do
  let D ← minusT A' A
  mergeT D

/-! ### The entrance rectangles -/

/-- **(18), linear in the difference**: a run `(l, r, c)` of `δ = q_t - q_s` on `a … μ` gives `c` on the names `l … r` and the sites `a … l-1`, and `-c` on the names `r+1 … μ` and the sites `l … r`.  Empty rectangles and `c = 0` are left out. -/
def inputRects (a μ : ℤ) : List Piece → Steps (List Rect)
  | [] => do tick; return []
  | p :: L => do
    tick
    let r ← inputRects a μ L
    let r := if p.2.2 = 0 ∨ μ ≤ p.2.1 then r else (⟨p.2.1 + 1, μ, p.1, p.2.1⟩, -p.2.2) :: r
    return if p.2.2 = 0 ∨ p.1 ≤ a then r else (⟨p.1, p.2.1, a, p.1 - 1⟩, p.2.2) :: r

/-- **The screen of `Q_t - Q_s`** on the names `a … μ` and the sites `a … b`.  Without a change there is no comparison and no flag. -/
def inputT (a μ b : ℤ) (A A' : List Piece) : Steps Screen := do
  let D ← gapT A A'
  let R ← inputRects a μ D
  match R with
  | [] => return sumScreen []
  | R => do
    let I ← rectsT a μ a b R
    return sumScreen [I.testT]

/-! ### The artificial row as a crew -/

/-- "The initial corrections on ordered segments": for requests `(i, x₀, x₁)`, ordered, all runs of `Q_t(i, ·) - Q_s(i, ·)` on `x₀ … x₁`. -/
def firstRunsT (Q : Screen) (d : ℕ) (L : List (ℤ × ℤ × ℤ)) : Steps (List (List Piece)) := do
  let S ← mapL (fun q : ℤ × ℤ × ℤ => (⟨q.2.1, q.2.2, q.1⟩ : Line)) L
  let P ← linesT Q.turn (d + 1) S
  traverseL mergeT P

/-- **The artificial row for P4**: all names start at the first cut; their changes there come from the screen `Q` of the inputs. -/
def lowCrew (a b : ℤ) (Q : Screen) (d : ℕ) (desk : ℕ → Desk ν) : Crew ν where
  d := a
  e := b
  first _ := a
  init k L := if k = 0 then firstRunsT Q d L else mapL (fun _ => []) L
  desk := desk

end Low

end RangeLIS.Curve
