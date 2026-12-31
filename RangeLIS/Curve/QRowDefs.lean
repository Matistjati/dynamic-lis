import RangeLIS.Curve.PWalker
import RangeLIS.Curve.STreeGood

/-!
# P6 and (17), first row: a row with a common initial factor — the program and the statements

**Paper:** `lem:row-screen`, `cor:row-long`.

| text | here |
|---|---|
| "Consider a product of the above type … tested at two dates inside one period" | `R : Bool → Row`, `Twins R`: the rows of P4 between the start `u` of the period and each of the two dates; the factors are the family at the first cut, then the raw groups (`(Twin.of R).factor`) |
| "Suppose the exterior difference is a sum of `≲ a` masks for `a ≤ D` actual events between the dates" | `Masks … K` |
| "Suppose any first input factor … has an ordered screen at cost `≲ 1+b+D` with `≲ a` flags, in addition to the stated initial input work" | `test 0`, `N 0`, `τ 0`; the initial input work is `P₀` |
| "Use P4–P5 at both dates for the lower and upper diagonal corners and for the feasible off-diagonal corners, on separate ordered lists" | `walkT`, eight calls in `prodScreen` |
| "use its screen and apply T5 separately to the whole groups. Inside the row each event has just one group. Thus all raw-factor flags sum to `≲ a`" | `test (k+1)`, one call for each group; `Σ c' k ≤ a` in `RowPrice` |
| "A boundary date can be served on the closing period's version, including any last physical change. This fixes the same input references for both calculations." | both rows start at the **same** `u`; a date that ends the period is given by the services of the period that ends, after its last event |
| "Finally if the period start has direct exterior values, apply S5" | `thinScreen` |
| (17), first row, boxes; "On two arbitrary dates the **final** screen flags `≲ a`" | `RowScreenGood`, `RowPrice` |
| "The direct exterior values at `u` plus the screen from `u` to the point date give point scores" | `dateT`, `DateGood` |

**Prices.**  `1 + g` multiplies `D` and the compressed list only (at most `F + 1` members, `F` flags), never the number `b` of boxes: the price of a box is `P.unit n 0`.  The allowances `PG k`, `τ k` are added once and not multiplied by `κ` or by a number of boxes.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)

variable {ν : Type} [Inhabited ν]

/-- **The screen of a row between two dates of one period.**  `C s`, `old s`: the services from the start of the period to the date `s`; `test 0`: the first factor, `test (k+1)`: the raw test of the group `k` between the two dates. -/
def rowScreenT (C : Bool → Crew ν) (low : ℤ → Steps ℤ) (old : Bool → ℤ → ℤ → Steps ℤ) (test : ℕ → List (Case ν) → Steps (List Bool)) (g d h e e' : ℕ) : Screen :=
  thinScreen (prodScreen ⟨walkT C low old g d h, test, low⟩ (g + 1) e) e'

/-- Direct values at one date and a screen from there to another date give the values at the other date. -/
def dateT (old : ℤ → ℤ → Steps ℤ) (Q : Screen) (L : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let V ← traverseL (fun x : ℤ × ℤ => old x.1 x.2) L
  let D ← Q.points L
  zipT (fun v d => v + d) V D

/-- The hypotheses of `walker_good` (P4 at both dates), of the tests, of the exterior difference, and the sizes. -/
structure RowSetting (R : Bool → Row) (C : Bool → Crew ν) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (low : ℤ → Steps ℤ) (old : Bool → ℤ → ℤ → Steps ℤ) (test : ℕ → List (Case ν) → Steps (List Bool))
    (κ φ κt D K n d h e e' : ℕ) (c PG P₀ N τ : ℕ → ℕ) : Prop where
  twins : Twins R
  rows : ∀ s, (R s).Good D
  crews : ∀ s, (C s).Good (R s) (fun k => Note (k + 1) s) κ φ D c PG P₀
  events : ∀ k < (R false).g, c k ≤ D
  /-- the first factor is an ordinary one: it needs no note -/
  plain : ∀ s i x, Note 0 s i x default
  low : ∀ i, (R false).a 0 ≤ i → i ≤ (R false).n₁ → (low i).val = (R false).l i ∧ (low i).cost ≤ κ
  /-- direct profiles at the start of the period, at the last cut -/
  old : ∀ s i j, ((R false).shape 0).Feas i j → (old s i j).val = (R s).F (R false).g false i j ∧ (old s i j).cost ≤ κ
  tests : ∀ k < (R false).g + 1, TestGood (Twin.of R).factor Note k (test k) (N k) κt (τ k)
  price : κ ≤ κt
  /-- "Suppose the exterior difference is a sum of `≲ a` masks" -/
  masks : Masks ((R false).shape 0) K (gap (Twin.of R).last)
  size : (R false).e - (R false).d < 2 ^ d ∧ d ≤ lg n + 1
  pairs : ((R false).n₁ + (R false).e) - ((R false).a 0 + (R false).d) + 1 < 2 ^ h ∧ h ≤ lg n + 1
  names : (R false).n₁ - (R false).a 0 + 1 ≤ 2 ^ e ∧ e ≤ lg n + 2
  axes : 2 * ((R false).n₁ - (R false).a 0) + 2 * ((R false).e - (R false).d) + 1 ≤ 2 ^ e' ∧ e' ≤ lg n + 3

/-- **(17), first row, for boxes of differences between two dates.**  `F` flags; an original box costs `P.unit n 0`; the rest is paid once. -/
def RowScreenGood (P : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (R : Bool → Row) (C : Bool → Crew ν) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (low : ℤ → Steps ℤ) (old : Bool → ℤ → ℤ → Steps ℤ) (test : ℕ → List (Case ν) → Steps (List Bool))
    (κ φ κt D K n d h e e' : ℕ) (c PG P₀ N τ : ℕ → ℕ), RowSetting R C Note low old test κ φ κt D K n d h e e' c PG P₀ N τ →
  let g := (R false).g
  let F := (∑ k ∈ Finset.range (g + 1), N k) + 2 * K
  let X := (κ + 1) * (φ + 1)
  let ρ := P.unit n 0 * ((F + 1) * ((g + 1) * (κt + 1 + X)) + X * ((g + 1) * (D + 1)) + ∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range (g + 1), P₀ k + ∑ k ∈ Finset.range (g + 1), τ k)
  (rowScreenT C low old test g d h e e').Good (rect ((R false).shape 0) (R false).d) (wide ((R false).shape 0) (gap (Twin.of R).last)) (P.unit n 0) F ρ ∧
    (rowScreenT C low old test g d h e e').Good ((R false).shape 0) (gap (Twin.of R).last) (P.unit n 0) F ρ

/-- **(17), first row, the numbers.**  `a` events between the dates, at most `D` in the period; the group `k` has `c' k` of them, its raw test the allowance `PR k` (T5: the active large terms at the two dates).
The first factor has at most `X a` failures and the price `U (X (D + 1))`. -/
def RowPrice : Prop := ∀ (U X D g a K κt : ℕ) (N τ c' PG PR P₀ : ℕ → ℕ), 1 ≤ U → 1 ≤ X → a ≤ D → K ≤ a → κt + 1 ≤ U * X → ∑ k ∈ Finset.range g, c' k ≤ a →
  N 0 ≤ X * a → τ 0 ≤ U * (X * (D + 1)) → (∀ k < g, N (k + 1) ≤ X * c' k ∧ τ (k + 1) ≤ U * (X * (c' k + 1) + PR k)) →
  let F := (∑ k ∈ Finset.range (g + 1), N k) + 2 * K
  F ≤ 4 * X * a ∧
    U * ((F + 1) * ((g + 1) * (κt + 1 + X)) + X * ((g + 1) * (D + 1)) + ∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range (g + 1), P₀ k + ∑ k ∈ Finset.range (g + 1), τ k) ≤
      20 * U ^ 2 * X ^ 2 * ((1 + g) * (D + 1)) + U ^ 2 * (∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range g, PR k + ∑ k ∈ Finset.range (g + 1), P₀ k)

/-- **(17) for points**: values at the start of the period, and the screen from there to the date. -/
def DateGood : Prop := ∀ (S : Shape) (D : Bool → Mat) (old : ℤ → ℤ → Steps ℤ) (Q : Screen) (κ κ' φ ρ : ℕ), (∀ i j, S.Feas i j → (old i j).val = D false i j ∧ (old i j).cost ≤ κ) → Q.Good S (gap D) κ' φ ρ →
  ∀ L : List (ℤ × ℤ), (∀ x ∈ L, S.Feas x.1 x.2) → OrderedPts L →
    (dateT old Q L).val = L.map (fun x => D true x.1 x.2) ∧ (dateT old Q L).cost ≤ (κ + κ' + 3) * (L.length + 1) + ρ

end RangeLIS.Curve.Pass
