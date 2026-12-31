import RangeLIS.Curve.RIndexDefs
import RangeLIS.Curve.RStatements

/-!
# The statements (contracts)

**Paper:** `lem:signed`, `lem:history`.

| text | here |
|---|---|
| "a matrix difference `D` is given by `u` signed constant rectangles, with all other values zero. Repetitions add." | `rectSum rs` |
| "In `≲ 1 + u` time one can prepare direct point reads and exact constancy tests on any subrectangle." | `RectGood` |
| "This also applies when each of `r` rows, or each column, is supplied by at most `k` signed intervals, with `u ≤ r k`." | the same with rectangles of one row or one column |
| "At most `2 k` ordered boxes are genuinely nonconstant, including after transposition" | `Masks.nonflat` (`RCount.lean`), used here |
| "For a sequence of stored comparisons with positive event counts summing to `k`, evaluate the sum on a list of `b` ordered boxes in `≲ 1 + b + k`, flagging `≲ k` boxes." | `SumGood`: at most `2 k` flags, price `· (b + 1)` and `· k` once; also on ordered points, none of which is flagged |

The two together give the hypothesis `Screen.Good` of R3 and R4, with `φ = 2 k` and `ρ = P k`: `ComparisonGood`.

**Differences.**  (1) `n` bounds the lengths of the axes; the number `u` of rectangles stands beside it in the logarithm.  (2) The remark "The same construction works directly from sparse first edges and mixed differences of a full rectangle" is not used and not stated.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)

/-- The sum of the signed rectangles at an entry. -/
def rectSum (rs : List Rect) : Mat := fun p j => (rs.map fun x => if (x.1.r₁ ≤ p ∧ p ≤ x.1.r₂) ∧ x.1.c₁ ≤ j ∧ j ≤ x.1.c₂ then x.2 else 0).sum

/-- **An exact constancy test**: the value of `D` on the box, or `none` exactly if there are two values. -/
def Exact (t : BoxTest) (S : Shape) (D : Mat) (κ : ℕ) : Prop := ∀ b : Box, b.In S →
  (∀ c, (t b).val = some c ↔ ∀ p j, b.Has p j → D p j = c) ∧ (t b).cost ≤ κ

/-- **R1, one comparison.** -/
def RectGood (P : Price) : Prop := ∀ (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (rs : List Rect), r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n →
  (∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) →
  let A := rectsT r₀ r₁ c₀ c₁ rs
  A.cost ≤ P.unit (n + rs.length) 0 * (rs.length + 1) ∧
    (∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → (A.val.readT p j).val = rectSum rs p j ∧ (A.val.readT p j).cost ≤ P.unit (n + rs.length) 0) ∧
    Exact A.val.testT (full r₀ r₁ c₀ c₁) (rectSum rs) (P.unit (n + rs.length) 0)

/-- The sum of the differences of a list. -/
def matSum (Ds : List (Mat × ℕ)) : Mat := fun p j => (Ds.map fun D => D.1 p j).sum

/-- The sum of the event counts. -/
def countSum (Ds : List (Mat × ℕ)) : ℕ := (Ds.map fun D => D.2).sum

/-- **R1, a sequence of comparisons.**  `D.2 ≥ 1` is the event count of the comparison `D.1`; the program does not get it. -/
def SumGood (P : Price) : Prop := ∀ (n κ : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (ts : List BoxTest) (Ds : List (Mat × ℕ)), r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n →
  List.Forall₂ (fun t D => Exact t (full r₀ r₁ c₀ c₁) D.1 κ ∧ Masks (full r₀ r₁ c₀ c₁) D.2 D.1 ∧ 1 ≤ D.2) ts Ds →
  (sumScreen ts).Good (full r₀ r₁ c₀ c₁) (matSum Ds) (P.unit n κ) (2 * countSum Ds) (P.unit n κ * countSum Ds)

/-- **R1 as it is used by R3 and R4**: stored comparisons, each from at most `u` signed rectangles and with a positive event count, give the screen of the sum. -/
def ComparisonGood (P : Price) : Prop := ∀ (n u : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (Cs : List (List Rect × ℕ)), r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n →
  (∀ C ∈ Cs, C.1.length ≤ u ∧ (∀ x ∈ C.1, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ Masks (full r₀ r₁ c₀ c₁) C.2 (rectSum C.1) ∧ 1 ≤ C.2) →
  let Ds := Cs.map fun C => (rectSum C.1, C.2)
  (sumScreen (Cs.map fun C => (rectsT r₀ r₁ c₀ c₁ C.1).val.testT)).Good (full r₀ r₁ c₀ c₁) (matSum Ds) (P.unit (n + u) 0) (2 * countSum Ds) (P.unit (n + u) 0 * countSum Ds)

end RangeLIS.Curve
