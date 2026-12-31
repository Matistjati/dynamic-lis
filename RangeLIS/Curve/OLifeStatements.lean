import RangeLIS.Curve.OLifeDefs
import RangeLIS.Curve.OOpenStatements
import RangeLIS.Curve.RBirthStatements
import RangeLIS.Curve.STreeGood
import RangeLIS.Curve.PWalker

/-!
# O4, replacements and requests inside the low life: the statements

**Paper:** `lem:low-life`.

| text | here |
|---|---|
| "This time one uses the shared selector of paper 2 and R2 on both products, `≲ 1 + m + r` per layer with `m` the population of its span at birth"; "The new references are valid because the group, its entrance cut and the labels of its full height range are unchanged"; "There is no loop over names" | `AttachGood`: the births of R2 (5) apply to the frozen artificial family; `m` = points of the cell, `r` = pivots, no number of names |
| "O1", what the shared selector needs of the family | `frozen_fits`: increasing differences, no decrease in the site, range at most `2 V` |
| (21) "For `m₀` ordered points or boxes within one period … `≲ 1 + m₀ + (1 + g₊ + g₋) D + Σ± P'_G`" | `LowScreenGood` with `price_21`; the build of the screen is (19) twice and `k`, the calls are (17) |
| "The screen leaves `≲ k` flags for `k` actual events between the requested dates" | `LowScreenGood`: `18 k + Σ_k N k`, `N k` the flags of the group `k` between the two dates |
| "The entrance rectangles (18) are tested **once** at the first factor, even though their consequences are felt at later cuts" | factor `0` of `lowFactor`; at most `12 k` of its places fail |
| "The other tests of P6 always use raw physical factors" | factors `k + 1`: `TestGood` for the raw group, a contract of the children |
| "For arbitrary dates in this crossing's life, use the two partial periods and all intervening complete periods as in T2. This adds `≲ k` beyond (21), still with `≲ k` flags" | `LifeGood` |

**Hypotheses and who supplies them.**  Turned and forward desks (`Desk.Good`): contracts of the groups at the level below, with their allowances.  `raw`: `groupTestGood` (T5 with S2), again with the allowance of the group.  `old`: the store `Opening.exit` of `openGood`.  The path operation and its price: `walker_good` and `rowScreenGood`, both proved.
**Not here**: the ordinary terms of a new generation (`≲ 1 + m`); T1 for them is the first selector alone.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB)
open RangeLIS.Curve.Pass (Desk walkT)
open RangeLIS.PaperText.Below (Ev runEv)
open DynLIS.CubeOuter (Price lg)

/-! ### Births -/

/-- **What the shared selector asks of the family**, at every cut of the opening. -/
def FrozenFits : Prop := ∀ (Z : Low) (V : ℕ) (k : ℕ), Z.Ok → Z.T false Z.a Z.b ≤ V → k ≤ Z.g → ∀ x₀ x₁, Z.a ≤ x₀ → x₁ ≤ Z.b →
  Rising (full Z.a Z.μ x₀ x₁) (Z.row.F k false) ∧ ∀ i x y, Z.a ≤ i → i ≤ Z.μ → x₀ ≤ x → x ≤ y → y ≤ x₁ → Z.row.F k false i x ≤ Z.row.F k false i y ∧ Z.row.F k false i y - Z.row.F k false i x ≤ 2 * V

/-- **A layer born during the period.**  `A` is the entrance store of the group `k`; the points `Zc` of the cell and its marks are those of the new geometry, of which the family knows nothing. -/
def AttachGood (P : Price) : Prop := ∀ (n κ V k : ℕ) (Z : Low) (A : Sweep) (X : Slab) (z₀ z₁ a b L : ℤ) (Zc : List Point) (mk : ℤ → Point) (ra rc : Entry) (h : ℤ → Steps ℤ), Z.Ok → Z.T false Z.a Z.b ≤ V → k ≤ Z.g →
  (famReadT A).Reads (full Z.a Z.μ Z.a Z.b) (Z.row.F k false) κ → X.Good n → (X.i₀ = Z.a ∧ X.i₁ = Z.μ) → (Z.a ≤ X.x₀ ∧ X.x₁ ≤ Z.b) → X.p₁ - X.p₀ < 2 ^ X.d → z₀ ≤ z₁ → z₁ - z₀ ≤ n →
  Sorted Zc → (Zc.map Prod.snd).Nodup → Zc.length ≤ n → Marks a b X.p₀ X.p₁ mk → (∀ p q, X.p₀ ≤ p → p < q → q ≤ X.p₁ → (mk p).2 < (mk q).2) →
  (∀ p, X.p₀ ≤ p → p ≤ X.p₁ → X.x₀ ≤ (mk p).2 ∧ (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) → 2 * V + Zc.length < L →
  MatReads ra κ (legA Zc a X.x₀ X.x₁ X.p₀ X.p₁ mk) → MatReads rc κ (legB Zc b X.p₀ X.p₁ z₀ z₁ mk) → let K := attachT A X z₀ z₁ ra rc h L Zc
    (∃ O : Origin, O.f = Z.row.F k false ∧ O.A = legFirst Zc a mk L ∧ O.C = legSecond Zc b mk L ∧ K.val.Good O n (P.unit n κ)) ∧ K.val.X = X ∧ K.val.z₀ = z₀ ∧ K.val.z₁ = z₁ ∧
      K.cost ≤ P.unit n κ * (Zc.length + (X.p₁ - X.p₀).toNat + 1)

/-! ### Two dates of one period -/

/-- A low crossing with two requested dates `s ≤ t` of one period: the opening is `P`, `es₁` are the events up to `s`, `es₂` those from `s` to `t`. -/
structure Between where
  g : ℕ
  cut : ℕ → ℤ
  a : ℤ
  μ : ℤ
  b : ℤ
  P : Finset PaperText.Below.Pt
  es₁ : List Ev
  es₂ : List Ev

/-- From the opening to `s` (`false`) or to `t` (`true`). -/
def Between.since (Y : Between) (d : Bool) : Low := ⟨Y.g, Y.cut, Y.a, Y.μ, Y.b, Y.P, if d then Y.es₁ ++ Y.es₂ else Y.es₁⟩

/-- From `s` to `t`; `Y.gap.count` is the number `k` of "actual events between the requested dates". -/
def Between.gap (Y : Between) : Low := ⟨Y.g, Y.cut, Y.a, Y.μ, Y.b, runEv Y.P Y.es₁, Y.es₂⟩

/-- The factors: the inputs `Q`, then the raw groups. -/
def lowFactor (Z : Low) : ℕ → Factor
  | 0 => ⟨fun i x => (Z.a ≤ i ∧ i ≤ Z.μ) ∧ Z.a ≤ x ∧ x ≤ Z.b, fun s => Z.row.F 0 s⟩
  | k + 1 => ⟨fun x j => Z.a ≤ x ∧ x ≤ j ∧ j ≤ Z.b, fun s => Z.row.M k s⟩

/-- **(21), the screen of `T_t - T_s` on the crossing.**
The path operation is P4 (`walkT`) on `lowCrew`, with its price proved in `walker_good` and P6 (`rowScreenGood`): **no price of a path is assumed.**  `desk s k`: the services of the forward group `k` between the opening and the date `s`, a contract with the allowance `PG k`; `raw k`: the raw tests of the group `k` between the two dates, with at most `N k` failing places, `κt` for each place and the allowance `τ k`.
A compressed list has at most `F + 1` members up to a factor, and each of them costs `κt + 1 + X` at each of the `g + 1` factors; an original box costs `P.unit n 0`. -/
def LowScreenGood (P : Price) : Prop := ∀ (ν : Type) [Inhabited ν] (Y : Between) (g' : ℕ) (cut' : ℕ → ℤ) (back : Bool → List (Desk ν)) (desk : Bool → ℕ → Desk ν) (old : Entry)
    (raw : ℕ → List (Case ν) → Steps (List Bool)) (Note' : ℕ → ℤ → ℤ → ν → Prop) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (κ φ κt D n d h e e' : ℕ) (c PG N τ : ℕ → ℕ) (PG' : Bool → ℕ → ℕ),
  (∀ s, (Y.since s).Ok ∧ Turned (Y.since s) g' cut' ∧ backCount (Y.since s) g' cut' ≤ D ∧ 3 * (Y.since s).count ≤ D) → D ≤ n → Y.b - Y.a ≤ n → (Y.b - Y.a < 2 ^ d ∧ d ≤ lg n + 1) → (Y.μ + Y.b - (Y.a + Y.a) + 1 < 2 ^ h ∧ h ≤ lg n + 1) →
  (Y.μ - Y.a + 1 ≤ 2 ^ e ∧ e ≤ lg n + 2) → (2 * (Y.μ - Y.a) + 2 * (Y.b - Y.a) + 1 ≤ 2 ^ e' ∧ e' ≤ lg n + 3) →
  -- the turned groups, from the opening to each of the two dates
  (∀ s, (back s).length = g' ∧ ∀ k (hk : k < (back s).length), ∃ c ≤ D, ((back s)[k]).Good ((Y.since s).back g' cut').row (Note' k) k κ φ D c (PG' s k)) →
  -- the forward groups, from the opening to each of the two dates, and the direct store of the last family
  (∀ k < Y.g, c k ≤ D ∧ ∀ s, (desk s k).Good (Y.since s).row (Note (k + 1) s) k κ φ D (c k) (PG k)) → old.Reads (full Y.a Y.μ Y.a Y.b) ((Y.since false).row.F Y.g false) κ →
  -- the raw tests of the forward groups between the two dates
  (∀ k < Y.g, TestGood (lowFactor Y.gap) Note (k + 1) (raw k) (N k) κt (τ k)) →
  let r := lowScreenT d Y.g e e' Y.a Y.μ Y.b back (fun Qs => walkT (fun s => lowCrew Y.a Y.b (Qs s) d (desk s)) (fun _ => return Y.a) (fun _ => old) Y.g d h) raw
  let F := 18 * Y.gap.count + ∑ k ∈ Finset.range Y.g, N k
  let X := (κ + 1) * (φ + 1)
  r.val.Good (full Y.a Y.μ Y.μ Y.b) (fun i j => Y.gap.T true i j - Y.gap.T false i j) (P.unit n 0) F
      (P.unit n 0 * ((F + 1) * ((Y.g + 1) * (κt + 1 + X)) + X * ((Y.g + 1) * (D + 1)) + ∑ k ∈ Finset.range Y.g, PG k + ∑ k ∈ Finset.range Y.g, τ k + Y.gap.count)) ∧
    r.cost ≤ P.unit n 0 * (∑ s : Bool, ∑ k ∈ Finset.range g', (X * (D + 1) + PG' s k) + D + 1)

/-- **The values at a date** `s`, from the opening and the screen between them. -/
def LowPointsGood : Prop := ∀ (Z : Low) (old : Entry) (Q : Screen) (κ φ ρ : ℕ), old.Reads (full Z.a Z.μ Z.μ Z.b) (Z.T false) κ → Q.Good (full Z.a Z.μ Z.μ Z.b) (fun i j => Z.T true i j - Z.T false i j) κ φ ρ →
  ∀ L : List (ℤ × ℤ), (∀ x ∈ L, (full Z.a Z.μ Z.μ Z.b).Feas x.1 x.2) → OrderedPts L →
    (lowPointsT old Q L).val = L.map (fun x => Z.T true x.1 x.2) ∧ (lowPointsT old Q L).cost ≤ (2 * κ + 3) * (L.length + 1) + ρ

/-- **(21), the numbers.**  `U`: the prices of the programs; `X = (κ + 1)(φ + 1)`; `c k` the events of the group `k` between the two dates, `m` those of the crossing; the groups are disjoint, so `Σ c k ≤ m ≤ D`; `PR k` is the allowance of the raw test of the group `k` (T5: the active large terms at the two dates).
Build and calls together are `≲ (1 + g + g') D + Σ P'_G`: **the allowances have a power of `U` only as a factor**, not `X`, not a number of requests. -/
def Price21 : Prop := ∀ (U X D g g' m κt : ℕ) (N τ c PG PR : ℕ → ℕ) (PG' : Bool → ℕ → ℕ), 1 ≤ U → 1 ≤ X → m ≤ D → κt + 1 ≤ U * X → ∑ k ∈ Finset.range g, c k ≤ m → (∀ k < g, N k ≤ X * c k ∧ τ k ≤ U * (X * (c k + 1) + PR k)) →
  let F := 18 * m + ∑ k ∈ Finset.range g, N k
  U * (∑ s : Bool, ∑ k ∈ Finset.range g', (X * (D + 1) + PG' s k) + D + 1) + U * ((F + 1) * ((g + 1) * (κt + 1 + X)) + X * ((g + 1) * (D + 1)) + ∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range g, τ k + m) ≤
      100 * U ^ 2 * X ^ 2 * ((1 + g + g') * (D + 1)) + U ^ 2 * (∑ k ∈ Finset.range g, PG k + ∑ k ∈ Finset.range g, PR k + ∑ s : Bool, ∑ k ∈ Finset.range g', PG' s k) ∧ F ≤ 19 * X * m

/-! ### Any two dates of the life -/

/-- **Any two dates**: `D₀`, `D₁` are the differences over the two partial periods, `Ds` those of the complete periods with their event counts (at least one each: a period of `D_i(y) ≥ 1` events), `k` all events between the two dates. -/
def LifeGood (P : Price) : Prop := ∀ (n κ φ φ' ρ ρ' : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (Q Q' : Screen) (D₀ D₁ : Mat) (M : List RectIndex) (Ds : List (Mat × ℕ)), r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n →
  Q.Good (full r₀ r₁ c₀ c₁) D₀ κ φ ρ → Q'.Good (full r₀ r₁ c₀ c₁) D₁ κ φ' ρ' →
  List.Forall₂ (fun I D => Exact I.testT (full r₀ r₁ c₀ c₁) D.1 κ ∧ Masks (full r₀ r₁ c₀ c₁) D.2 D.1 ∧ 1 ≤ D.2) M Ds →
  (lifeScreen Q M Q').Good (full r₀ r₁ c₀ c₁) (fun p j => D₀ p j + matSum Ds p j + D₁ p j) (P.unit n κ) (φ + 2 * countSum Ds + φ') (ρ + P.unit n κ * countSum Ds + ρ')

end RangeLIS.Curve.Low
