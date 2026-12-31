import RangeLIS.Curve.RBirthDefs
import RangeLIS.Curve.RLayerStatements

/-!
# R2 (5) and R5, the birth of a layer; the legs as `Path`: the statements

**Paper:** `lem:joint`, `lem:layer-solvers`.

| text | here |
|---|---|
| (5) "At a high cell of birth population `m` with `r` pivots and `N` ordered names, the two initial restricted oracles in H therefore cost `≲ 1 + m + r + N`" | `LegBirthGood`: `≲ 1 + m + r`, no `N`; the `N` is paid in `BirthGood` |
| paper 2, "Start"; "with (5) and R4 initialize a live maximum" | `SoloGood` |
| "These extensions preserve increasing differences" (H) | `first_rising`, `second_rising` (`RLegs.lean`) |
| "Individual geometric changes in each leg are masks through ordered matrices, even on the extended domain, by paper 2" (R5) | `LegPath`, from `c` single events of the grid |

**Which slope.**  These rules and `LegPath` need only `1 ≤ L`, since a physical step is at most one.  The oracle of `LegBirthGood` needs that `L` is more than the range of all weights plus the number of points: "greater than `100` times the sum of the ranges and absolute bounds for the actual input and score values".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open WaveLIS
open RangeLIS.BelowHalf (Dual.Base)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB)
open DynLIS.CubeOuter (Price lg)

/-- **`c` single events**: in each a point appears or disappears.  After each event every slot and every height has at most one point. -/
inductive Dates : ℕ → List Point → List Point → Prop
  | refl {Z : List Point} : Sorted Z → (Z.map Prod.snd).Nodup → Dates 0 Z Z
  | gone {c : ℕ} {Z Z' : List Point} (z : Point) : Dates c Z Z' → Dates (c + 1) Z (Z'.erase z)
  | came {c : ℕ} {Z Z' Z'' : List Point} (z : Point) : Dates c Z Z' → Sorted Z'' → (Z''.map Prod.snd).Nodup → Z' = Z''.erase z → Dates (c + 1) Z Z''

/-- **Where `Path` comes from**: both extended legs, at the dates of `c` events; the marks stay. -/
def LegPath : Prop := ∀ (c : ℕ) (Z Z' : List Point) (a b x₀ x₁ p₀ p₁ z₀ z₁ L : ℤ) (mk : ℤ → Point), Dates c Z Z' → Marks a b p₀ p₁ mk → 1 ≤ L →
  Path (full x₀ x₁ p₀ p₁) c (legFirst Z a mk L) (legFirst Z' a mk L) ∧ Path (full p₀ p₁ z₀ z₁) c (legSecond Z b mk L) (legSecond Z' b mk L)

/-- **The initial functions of one live maximum from a restricted oracle.** -/
def SoloGood (P : Price) : Prop := ∀ (n κ : ℕ) (p₀ p₁ z₀ z₁ : ℤ) (C : Pick₂) (w : ℤ → Steps ℤ) (c : Entry) (W : ℤ → ℤ) (M : Mat), p₀ ≤ p₁ → p₁ - p₀ ≤ n → z₀ ≤ z₁ → z₁ - z₀ ≤ n →
  Rising (full p₀ p₁ z₀ z₁) M → (∀ p, p₀ ≤ p → p ≤ p₁ → (w p).val = W p ∧ (w p).cost ≤ κ) → c.Reads (full p₀ p₁ z₀ z₁) M κ →
  (∀ j q q', z₀ ≤ j → j ≤ z₁ → p₀ ≤ q → q ≤ q' → q' ≤ p₁ → IsLeast (Winners q q' fun p => W p + M p j) (C j q q').val.1 ∧ (C j q q').cost ≤ κ) →
  ∃ G g u, (soloBase C w c p₀ p₁ z₀ z₁).Good (P.unit n κ) (full p₀ p₁ z₀ z₁) M W G g u

/-- **(5): the birth.**  The marks have strictly increasing heights ("ordered by strictly increasing height"; else two artificial offers can tie), all at least `x₀`; the names are ordered and have finite weights on all sites that do not decrease. -/
def LegBirthGood (P : Price) : Prop := ∀ (n κ : ℕ) (X : Slab) (z₀ z₁ a b L : ℤ) (Z : List Point) (mk : ℤ → Point) (f : Mat) (rf ra rc : Entry) (h : ℤ → Steps ℤ), X.Good n → X.p₁ - X.p₀ < 2 ^ X.d →
  z₀ ≤ z₁ → z₁ - z₀ ≤ n → Sorted Z → (Z.map Prod.snd).Nodup → Z.length ≤ n → Marks a b X.p₀ X.p₁ mk → (∀ p q, X.p₀ ≤ p → p < q → q ≤ X.p₁ → (mk p).2 < (mk q).2) → (∀ p, X.p₀ ≤ p → p ≤ X.p₁ → X.x₀ ≤ (mk p).2 ∧ (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) →
  Rising X.left f → (∀ i x y, X.left.Feas i x → X.left.Feas i y → x ≤ y → f i x ≤ f i y ∧ f i y - f i x + Z.length < L) → rf.Reads X.left f κ →
  MatReads ra κ (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) → MatReads rc κ (legB Z b X.p₀ X.p₁ z₀ z₁ mk) → let K := legBirthT X z₀ z₁ rf ra rc h L Z
    (∃ O : Origin, O.f = f ∧ O.A = legFirst Z a mk L ∧ O.C = legSecond Z b mk L ∧ K.val.Good O n (P.unit n κ)) ∧ K.val.X = X ∧ K.val.z₀ = z₀ ∧ K.val.z₁ = z₁ ∧
      (extA ra h L).Reads X.right (legFirst Z a mk L) (P.unit n κ) ∧ (extC rc h L).Reads (full X.p₀ X.p₁ z₀ z₁) (legSecond Z b mk L) (P.unit n κ) ∧
      K.cost ≤ P.unit n κ * (Z.length + (X.p₁ - X.p₀).toNat + 1)

end RangeLIS.Curve
