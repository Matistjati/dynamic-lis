import RangeLIS.Curve.TAdoptStatements
import RangeLIS.Curve.RLegs

/-!
# T2: the grid facts for a high cell with the steep extension of H

**Paper:** `lem:adoptions`, `lem:edges`.

The legs are `legFirst Z a mk L`, `legSecond Z b mk L` (R5), with a slope `L` greater than the number of points.
* **`legs_offer`**: for `Standing.offer`: every pivot gives at most the raw score, one that is not eligible gives less.
* **`leg_slope`**: for `Standing.slope`: no first leg falls by more than `L` in one step.
* `legs_hit`: an eligible pivot on a longest chain gives the raw score, in the form of `Standing.cover`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open WaveLIS

variable {Z : List Point} {a b L x j : ℤ} {mk : ℤ → Point} {p : ℤ}

theorem few_score (hL : (Z.length : ℤ) < L) (u v : Point) : score Z u v < L := by
  have := DynLIS.lis_le_length ((Z.filter (WaveLIS.interior u v)).map Prod.snd)
  have h := List.length_filter_le (WaveLIS.interior u v) Z
  rw [List.length_map] at this
  unfold score; omega

/-- **"any feasible concatenation of the legs is a physical candidate"**, and an artificial one is negative. -/
theorem legs_offer (hZ : Sorted Z) (hL : (Z.length : ℤ) < L) (hp : a ≤ (mk p).1 ∧ (mk p).1 ≤ b) (hxj : x ≤ j) :
    legFirst Z a mk L x p + legSecond Z b mk L p j ≤ score Z (a, x) (b, j) ∧ (¬ (x ≤ (mk p).2 ∧ (mk p).2 ≤ j) → legFirst Z a mk L x p + legSecond Z b mk L p j < score Z (a, x) (b, j)) := by
  have pos := score_pos Z (a, x) (b, j)
  have l0 : 0 < L := by omega
  unfold legFirst legSecond
  by_cases h1 : x ≤ (mk p).2 <;> by_cases h2 : (mk p).2 ≤ j
  · rw [if_pos h1, if_pos h2]
    exact ⟨score_join hZ (⟨hp.1, h1⟩ : ((a, x) : Point) ≤ mk p) (⟨hp.2, h2⟩ : mk p ≤ (b, j)), fun h => absurd ⟨h1, h2⟩ h⟩
  · rw [if_pos h1, if_neg h2]
    have := few_score hL (a, x) (mk p)
    have : L * 1 ≤ L * ((mk p).2 - j) := mul_le_mul_of_nonneg_left (by omega) l0.le
    constructor
    · linarith
    · intro _; linarith
  · rw [if_neg h1, if_pos h2]
    have := few_score hL (mk p) (b, j)
    have : L * 1 ≤ L * (x - (mk p).2) := mul_le_mul_of_nonneg_left (by omega) l0.le
    constructor
    · linarith
    · intro _; linarith
  · omega

/-- **The slope of a first leg.** -/
theorem leg_slope (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (hL : 1 ≤ L) {Λ : ℤ} (hΛ : L ≤ Λ) (x p : ℤ) : legFirst Z a mk L x p - Λ ≤ legFirst Z a mk L (x + 1) p := by
  unfold legFirst
  by_cases h1 : x + 1 ≤ (mk p).2
  · rw [if_pos (by omega), if_pos h1]
    have := down_near hZ hd a (show x ≤ x + 1 by omega) (mk p)
    linarith
  · rw [if_neg h1]
    by_cases h2 : x ≤ (mk p).2
    · have e : (mk p).2 = x := by omega
      rw [if_pos h2, score_flat (u := (a, x)) (v := mk p) (by dsimp only; omega), e]
      have : -L * (x + 1 - x) = -L := by ring
      linarith
    · rw [if_neg h2]
      have : -L * (x + 1 - (mk p).2) = -L * (x - (mk p).2) - L := by ring
      linarith

/-- An eligible pivot with a longest chain through it. -/
theorem legs_hit (h : x ≤ (mk p).2 ∧ (mk p).2 ≤ j) (e : score Z (a, x) (mk p) + score Z (mk p) (b, j) = score Z (a, x) (b, j)) : legFirst Z a mk L x p + legSecond Z b mk L p j = score Z (a, x) (b, j) := by
  unfold legFirst legSecond; rw [if_pos h.1, if_pos h.2, e]

end RangeLIS.Curve
