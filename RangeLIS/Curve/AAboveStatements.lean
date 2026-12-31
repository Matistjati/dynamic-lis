import RangeLIS.Curve.AGrowStatements
import RangeLIS.Curve.KAboveStatements

/-!
# Lists above one third: what is proved

**Paper:** `lem:regions`, `def:group`.

cor:lists of §19 (the longer text) for thm:above-third.  The hypothesis is `AboveText Φ` (`KAboveStatements.lean`).

| text | here |
|---|---|
| "also hold for lists that never have more than `n` places, with the updates assign, empty, insert, delete" | `ListsBounds` for `listOf`, as in `CurveLists` |
| "for all integers `n ≥ 2` and `S` with `n^(1/3+ε) ≤ S ≤ n`" | the same; larger `ε` than `1/6` are allowed |
| "we use `2X` in place of `n` and `min(5S, 2X)` in place of `S`" | `lessS S N = min (5 S) N` for `N = 2 slotN n` |
| "`Õ(1)` for the updates only makes `κ` larger" | `κ` depends on `ε` and `B` only, and comes before `n` and `S` |

cor:growth is claimed for thm:main only, so there is no statement on growth here.
Not in the statement, as in `AboveText`: the powers of `n` are given to the program; the bound for the first `m` updates has a term `D n L^κ` in addition to the preprocessing, which the text does not have.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open RangeLIS.PaperText.XGap
open RangeLIS.Gap (slotN)
open RangeLIS.Curve.Ind (Step)
open RangeLIS.Curve.Top

/-- "`min(5S, 2X)` in place of `S`", for `N = 2X` integers. -/
def lessS (S N : ℕ) : ℕ := min (5 * S) N

/-- **cor:lists for thm:above-third**: the first `m` updates together `(n + m S) log^κ n`, each query `√(n/S) log^κ n`. -/
def AboveLists (Φ : ℕ → Step) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : Nums) (κ : ℕ) (D : ℝ), ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n →
  let L := Real.logb 2 n ^ κ; let bits := aboveBits N (2 * slotN n) (lessS S (2 * slotN n))
  (bits : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (fun m => aboveText Φ N m (lessS S m)) n z) (listMem (fun m => AboveStores Φ N m (lessS S m)) n z) z B D bits n (n * L) (S * L) (√((n : ℝ) / S) * L)

end RangeLIS.Curve.Above
