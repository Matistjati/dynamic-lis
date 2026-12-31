import RangeLIS.Curve.ESides
import RangeLIS.Curve.ESelDefs
import RangeLIS.CubeOuter.Contracts

/-!
# E1–E5: the plan of the three regions, and the contract of the selector (definitions only)

**Paper:** `lem:query`, `lem:assignments`, `sec:limits`, `lem:pick`, `lem:right`, `sec:left`.

* `Plan`, `curve`: E3–E5; the theorem is `Proved.outer` in `EProofOuter.lean`.
* `SelectorGood`: (36); the proof is `Proved.selectorGood` in `ESelPRun.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Mat)

/-! ### The three regions -/

/-- Which of the constructions E4 (LEFT and CENTER), E3 for `1/3 < α < 1/2`, E3 for `1/2 ≤ α`. -/
inductive Side
  | left
  | right
  | wide

/-- The fixed rational choices. -/
structure Plan where
  side : Side
  α : ℚ
  s : ℚ

namespace Plan

variable (P : Plan)

noncomputable def S (n : ℕ) : ℕ := sS P.α n

/-- The epoch; `M` is the logarithmic factor of B3. -/
noncomputable def E (M n : ℕ) : ℕ :=
  match P.side with
  | .wide => min (sS P.α n / M) ⌈(n : ℝ) / sS P.α n⌉₊
  | _ => sS P.α n * sR P.α n

/-- A layer of a large high cell of the exterior has `≲ S / J` pivots: "threshold `⌈S J y⌉`". -/
noncomputable def J (n : ℕ) : ℕ :=
  match P.side with
  | .left => sJ P.α P.s 0 n
  | .right => sJs P.α n
  | .wide => sS P.α n

/-- The factor of the additive prices of the exterior: `P_C ≲ Ep y`. -/
noncomputable def Ep (n : ℕ) : ℕ :=
  match P.side with
  | .left => sF P.α P.s n ^ 3 * sJ P.α P.s 0 n
  | .right => sJs P.α n + sF P.α P.s n ^ 3 * sJ P.α P.s 0 n
  | .wide => 1

/-- The price of a layer of a small high cell: enumeration on LEFT, (37) on RIGHT. -/
noncomputable def q (n : ℕ) : ℕ :=
  match P.side with
  | .left => sS P.α n
  | _ => ⌈√((n : ℝ) / sS P.α n)⌉₊

/-- The conditions on the numbers. -/
def Ok : Prop :=
  match P.side with
  | .left => (0 < P.α ∧ P.α ≤ 1 / 3) ∧ (0 < P.s ∧ P.s ≤ 1 / 10) ∧ (P.s : ℝ) ≤ tee P.α / 64
  | .right => (1 / 3 < P.α ∧ P.α < 1 / 2) ∧ (0 < P.s ∧ P.s ≤ 1 / 10) ∧ (P.s : ℝ) ≤ (tee P.α - 1) / 10
  | .wide => 1 / 2 ≤ P.α ∧ P.α ≤ 1

end Plan

/-- The exponent of the query. -/
noncomputable def curve (a : ℝ) : ℝ := max (1 - 2 * a) ((1 - a) / 2)

/-! ### E2 -/

/-- **(36).**  For every history of one layer, `D ≥ 1`, with `ℓ` a bound of the lengths at all dates (`ℓ = 2Λ` in the text): the build costs `≲ 1 + r + ℓ`; the first `m` events together `≲ m (1 + r) + ⌊m/D⌋ (1 + r + ℓ)`, for every `m`;
a question at any date returns the exact best **of the layer** for `≲ 1 + min(D, r)`. -/
def SelectorGood (P : Price) : Prop := ∀ (n κ D ℓ : ℕ) (g : Geo) (h : ℤ → ℤ) (A C : ℕ → Mat) (a c : ℕ → List (ℤ × ℤ)) (R : ℕ → Legs), 1 ≤ D → g.Ok h →
  (∀ t, Scores g h (A t) (C t) ℓ) → (∀ t, (R t).Reads g h (A t) (C t) κ) → (∀ t, Change g h (A t) (C t) (A (t + 1)) (C (t + 1)) (a t) (c t)) →
  g.x1 - g.x0 ≤ n → g.z1 - g.z0 ≤ n → g.r ≤ n → D ≤ n →
  (runT D R g a c 0).cost ≤ P.unit n κ * (1 + g.r.toNat + ℓ) ∧
  (∀ m, ∑ t ∈ Finset.range m, (runT D R g a c (t + 1)).cost ≤ P.unit n κ * (m * (1 + g.r.toNat) + m / D * (1 + g.r.toNat + ℓ))) ∧
  ∀ t x j, g.x0 ≤ x → x ≤ g.x1 → g.z0 ≤ j → j ≤ g.z1 → let o := (runT D R g a c t).val.askT D (R t) g x j
    Largest (fun k => (1 ≤ k ∧ k ≤ g.r) ∧ x ≤ h k ∧ h k ≤ j) (fun k => A t x k + C t k j) o.val ∧ o.cost ≤ P.unit n κ * (1 + min D g.r.toNat)

end RangeLIS.Curve.Rates
