import RangeLIS.Curve.ODivDefs
import RangeLIS.Curve.PStatements
import RangeLIS.Curve.RIndexStatements

/-!
# O2, recovering a current divider: the statements

**Paper:** `lem:divider`.

| text | here |
|---|---|
| "The turn maps the terminal at height `μ` to height zero and the start at `x ≤ μ` to terminal `μ - x`. … The product at the end of this row therefore gives `q_s(x)`" | `BackProfile` |
| "Apply the point and vertex conventions of paper 2"; the turned row is a physical row | `BackOk`; with `Src.Ok.good` it satisfies `Row.Good` |
| (19) `≲ (1 + g₋) D + Σ₋ P'_G` for the runs of `q_t - q_u` | `DividerGood`; at most `2 D + 1` runs: "Keep the coalesced net result at each step" |
| "For two dates separated by `k` events the resulting difference of `q`'s has magnitude at most `k` and internal variation at most `2k` regardless of its previous age" | `GapGood`: at most `2 k + 1` runs, from lists of any age |
| (18) for the difference: "By S4 these rectangles give a screen of `Q` on `m` ordered boxes for `≲ 1 + m + k` beyond (19), with `O(k)` flags" | `InputGood`: at most `6 k` flags, and none if `k = 0` |
| "They give the initial corrections on ordered segments too. … This proves the initial requirements of P4 and P6" | `LowCrewGood`: the fields `ends`, `first`, `init` of `Crew.Good` are proved, the allowance `P₀` of the first cut is `0` |

**Hypotheses and who supplies them.**  `Z.Ok`: a valid array and valid events.  The desks of the turned and of the forward groups (`Desk.Good`) are **contracts**: the groups of the two rows, at the level below in the induction of D (their allowances `PG k` are the prices `P'_G`); nobody supplies them inside O.  The screen index: `ComparisonGood` (R1, proved in `RIndexGood.lean`).
**The dates.**  In `DividerGood` the date `u` (`Z.P`) is the opening and `Z.es` are the events up to the requested date.  In `GapGood`, `InputGood`, `LowCrewGood` the row `Z` runs from `s` to `t`, `Z.count` is the number `k` of events between them, and `q₀` is the divider at the opening, of any age.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.Pass (Row Desk Crew)
open DynLIS.CubeOuter (Price lg)

/-! ### The turned row -/

/-- The cuts `cut'` of the turned row run through the turned slab. -/
structure Turned (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ) : Prop where
  first : cut' 0 = -Z.cut Z.g
  last : cut' g' = -Z.cut 0
  cuts : ∀ k < g', cut' k ≤ cut' (k + 1)

/-- The turned row is a physical row in the sense of `OPhys.lean`. -/
def BackOk : Prop := ∀ (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ), Z.Ok → Turned Z g' cut' → (Z.back g' cut').Ok (cut' 0)

/-- **"The product at the end of this row therefore gives `q_s(x)`."** -/
def BackProfile : Prop := ∀ (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ), Z.Ok → Turned Z g' cut' → ∀ s x, Z.a ≤ x → x ≤ Z.μ → Z.q s x = (Z.back g' cut').row.F g' s 0 (Z.μ - x)

/-- The events of the turned row: a slot in the slab, a height in `(a, μ]`. -/
def backCount (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ) : ℕ := (Z.back g' cut').count (cut' 0) (cut' g')

/-- **(19).** -/
def DividerGood (P : Price) : Prop := ∀ (ν : Type) (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ) (route : List (Desk ν)) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ φ D n d : ℕ) (PG : ℕ → ℕ),
  Z.Ok → Turned Z g' cut' → backCount Z g' cut' ≤ D → route.length = g' →
  (∀ k (hk : k < route.length), ∃ c ≤ D, (route[k]).Good (Z.back g' cut').row (Note k) k κ φ D c (PG k)) → Z.μ - Z.a < 2 ^ d → d ≤ lg n + 1 →
  let r := dividerT d Z.a Z.μ route
  Runs (fun x => Z.q true x - Z.q false x) Z.a Z.μ r.val ∧ r.val.length ≤ 2 * D + 1 ∧
    r.cost ≤ P.unit n 0 * (∑ k ∈ Finset.range g', ((κ + 1) * (φ + 1) * (D + 1) + PG k) + D + 1)

/-! ### Two dates -/

/-- **The difference of two lists of the same opening**, of any age: at most `2 k + 1` runs for the `k` events between the two dates. -/
def GapGood (P : Price) : Prop := ∀ (Z : Low) (q₀ : ℤ → ℤ) (A A' : List Piece), Z.Ok → Runs (fun x => Z.q false x - q₀ x) Z.a Z.μ A → Runs (fun x => Z.q true x - q₀ x) Z.a Z.μ A' →
  let r := gapT A A'
  Runs (fun x => Z.q true x - Z.q false x) Z.a Z.μ r.val ∧ r.val.length ≤ 2 * Z.count + 1 ∧ (∀ x, Z.a ≤ x → x ≤ Z.μ → |Z.q true x - Z.q false x| ≤ Z.count) ∧
    r.cost ≤ P.unit 0 0 * (A.length + A'.length + 1)

/-- **The screen of the inputs `Q_t - Q_s`.** -/
def InputGood (P : Price) : Prop := ∀ (Z : Low) (n : ℕ) (q₀ : ℤ → ℤ) (A A' : List Piece), Z.Ok → Z.b - Z.a ≤ n → Z.count ≤ n → Runs (fun x => Z.q false x - q₀ x) Z.a Z.μ A →
  Runs (fun x => Z.q true x - q₀ x) Z.a Z.μ A' →
  let r := inputT Z.a Z.μ Z.b A A'
  r.val.Good (Z.row.shape 0) (Z.row.turn 0) (P.unit n 0) (6 * Z.count) (P.unit n 0 * Z.count) ∧ r.cost ≤ P.unit n 0 * (A.length + A'.length + Z.count + 1)

/-- **The artificial row for P4 (and so for P6).**  Only the desks of the groups are assumed. -/
def LowCrewGood (P : Price) : Prop := ∀ (ν : Type) (Z : Low) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ κ' φ D n d : ℕ) (c PG : ℕ → ℕ) (Q : Screen) (desk : ℕ → Desk ν), Z.Ok → 3 * Z.count ≤ D →
  Z.b - Z.a < 2 ^ d → d ≤ lg n + 1 → Z.b - Z.a ≤ n → Q.Good (Z.row.shape 0) (Z.row.turn 0) κ' (6 * Z.count) (κ' * Z.count) →
  (∀ k < Z.g, (desk k).Good Z.row (Note k) k κ φ D (c k) (PG k)) →
  (lowCrew Z.a Z.b Q d desk).Good Z.row Note (κ + P.unit n κ') φ D c PG fun _ => 0

end RangeLIS.Curve.Low
