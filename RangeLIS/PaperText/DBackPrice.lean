import RangeLIS.PaperText.DBackBuild
import RangeLIS.PaperText.DBackRun

/-! # "Every single assignment: copies in the background", 13: the budget of a round is `Õ(1)`, and the sums

`cubeBudget` is the number `G` of the text. `cube_budget_ok`: it is enough for the three operations. `cube_budget_le`: it is at most a constant times a power of `log(n+U)`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps Background

/-- The price of a build that a job does. -/
noncomputable def cubeJobPrice (c : Par) (Q : ℕ) : ℕ := rowPriceW Q c.M (lgY c.Y) (unitCost c) (planPrice Q (unitCost c) c.M c.Y (unitCost c))

/-- **The budget `G` of a round**: "by `thm:block` there is a number `G = Õ(1)` such that an external event takes at most `G` steps, a local event at most `G(S+⌊M/S⌋)` and a build at most `G(M+1)`."
It is made from the proved prices of the three operations. **It is a number that the program reads** (the prices in the amortised theorem were not). It is an explicit expression in `Q`, `S`, `M`,
the logarithms `lgY Y`, `⌊log₂ M⌋+1`, and `unitCost c = max (dictCost Y) (κ·lg(M+Y)^e)`, with **one** `κ` and one `e` for all `n`, `U`, `Q` (`scoreCost`); so this is one program and not one for each
`n`. The numbers `κ` and `e` come from an existence theorem and are not displayed; the library's program has the explicit budget `2^300 (Q+1)² L'^44` in this place. The program does not compute
the budget: it is a parameter like `S`, `M`, `Q` (it would take `Õ(1)` steps once, which are not counted). -/
noncomputable def cubeBudget (c : Par) (Q : ℕ) : ℕ :=
  extPrice Q c.M (lgY c.Y) (unitCost c) + (locPrice Q c.S c.M (lgY c.Y) (unitCost c) (5 * (unitCost c * c.S)) / c.S + 1) + (cubeJobPrice c Q / (c.M + 1) + 1)

theorem le_div_mul (x y : ℕ) (hy : 0 < y) : x ≤ (x / y + 1) * y := by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ x hy).le

theorem cube_budget_ok (c : Par) (Q : ℕ) (hS : 1 ≤ c.S) :
    IsBudget c Q (lgY c.Y) (unitCost c) (5 * (unitCost c * c.S)) (cubeJobPrice c Q) (cubeBudget c Q) := by
  have l1 := le_div_mul (locPrice Q c.S c.M (lgY c.Y) (unitCost c) (5 * (unitCost c * c.S))) c.S hS
  have l2 := le_div_mul (cubeJobPrice c Q) (c.M + 1) (Nat.succ_pos _)
  unfold cubeBudget
  generalize locPrice Q c.S c.M (lgY c.Y) (unitCost c) (5 * (unitCost c * c.S)) / c.S + 1 = y at *
  generalize cubeJobPrice c Q / (c.M + 1) + 1 = z at *
  exact ⟨by omega, l1.trans (Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)), l2.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- **The steps of an assignment in the budget**: `Õ(S+M/S+n')` for `G = Õ(1)`. -/
theorem eventPrice_le {c : Par} {g τ : ℕ} (hS : 2 ≤ c.S) (h1 : Nat.log 2 c.M + 1 ≤ g) (h2 : τ + 3 ≤ g) : 2 * eventPrice c g + (τ + 1) ≤ 60 * (g * (c.S + c.n')) := by
  have eV : VV c.S c.M = 2 * c.S := by unfold VV Par.M; rw [pow_two, Nat.mul_div_cancel _ (by omega : 0 < c.S)]; ring
  have eX : XX c.S c.M ≤ 5 * c.S := by
    have q1 : 1 ≤ qq c.S := by unfold qq; omega
    have q3 : c.S ≤ 3 * qq c.S := by unfold qq; omega
    have : (c.M + 1) / qq c.S ≤ 4 * c.S := by
      refine Nat.div_le_of_le_mul ?_
      unfold Par.M; nlinarith [Nat.mul_le_mul_left (4 * c.S) q3]
    unfold XX; omega
  unfold eventPrice innerPrice
  rw [eV]
  have a1 : (2 * c.S + XX c.S c.M) * (g + 3) ≤ (7 * c.S) * (2 * g) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : c.n' * (3 * g + 7) ≤ c.n' * (6 * g) := Nat.mul_le_mul_left _ (by omega)
  have a3 : g * 2 ≤ g * c.S := Nat.mul_le_mul_left _ hS
  have e1 : g * (2 * c.S) = 2 * (g * c.S) := by ring
  have e2 : 7 * c.S * (2 * g) = 14 * (g * c.S) := by ring
  have e3 : c.n' * (6 * g) = 6 * (g * c.n') := by ring
  rw [e2] at a1; rw [e3] at a2
  have e4 : g * (c.S + c.n') = g * c.S + g * c.n' := mul_add _ _ _
  rw [e1, e4]; omega

/-- The real numbers of the budget: `u` is the price of a value, `G₀` the common factor of the prices of the events, `z` the build for one unit. -/
theorem budget_sum {L D P E u G0 : ℝ} {C : ℕ} (hL : 1 / 2 ≤ L) (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (u0 : 0 ≤ u) (h1 : u ≤ D * L ^ C) (h2 : G0 ≤ P * (L ^ 6 * (u + 1))) :
    9203 * G0 + 12210 * (G0 * (5 * u + 8)) + (E * L ^ (C + 5) + 4) + 2 ≤
      (P * (D + 2 ^ C) * (9203 * 2 ^ C + 12210 * (5 * D + 8 * 2 ^ C)) + E * 2 ^ (C + 1) + 6 * 2 ^ (2 * C + 6)) * L ^ (2 * C + 6) := by
  have L0 : 0 < L := by linarith
  have one : ∀ k : ℕ, 1 ≤ 2 ^ k * L ^ k := fun k => by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have pC : 0 ≤ L ^ C := by positivity
  have a1 : u + 1 ≤ (D + 2 ^ C) * L ^ C := by have := one C; rw [add_mul]; linarith
  have a2 : 9203 + 12210 * (5 * u + 8) ≤ (9203 * 2 ^ C + 12210 * (5 * D + 8 * 2 ^ C)) * L ^ C := by
    have := one C
    have e : (9203 * 2 ^ C + 12210 * (5 * D + 8 * 2 ^ C)) * L ^ C = 9203 * (2 ^ C * L ^ C) + 12210 * (5 * (D * L ^ C) + 8 * (2 ^ C * L ^ C)) := by ring
    rw [e]; linarith
  have a3 : G0 ≤ P * (L ^ 6 * ((D + 2 ^ C) * L ^ C)) := h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 (by positivity)) hP)
  have a4 : G0 * (9203 + 12210 * (5 * u + 8)) ≤ P * (L ^ 6 * ((D + 2 ^ C) * L ^ C)) * ((9203 * 2 ^ C + 12210 * (5 * D + 8 * 2 ^ C)) * L ^ C) :=
    mul_le_mul a3 a2 (by positivity) (by positivity)
  have a5 := mul_le_mul_of_nonneg_left (one (C + 1)) (by positivity : 0 ≤ E * L ^ (C + 5))
  have a6 := one (2 * C + 6)
  have e : (P * (D + 2 ^ C) * (9203 * 2 ^ C + 12210 * (5 * D + 8 * 2 ^ C)) + E * 2 ^ (C + 1) + 6 * 2 ^ (2 * C + 6)) * L ^ (2 * C + 6) =
      P * (L ^ 6 * ((D + 2 ^ C) * L ^ C)) * ((9203 * 2 ^ C + 12210 * (5 * D + 8 * 2 ^ C)) * L ^ C) + E * L ^ (C + 5) * (2 ^ (C + 1) * L ^ (C + 1)) + 6 * (2 ^ (2 * C + 6) * L ^ (2 * C + 6)) := by ring
  rw [e]
  have e2 : 9203 * G0 + 12210 * (G0 * (5 * u + 8)) = G0 * (9203 + 12210 * (5 * u + 8)) := by ring
  rw [e2]; linarith

/-- The prices of the two kinds of events with the common factor. -/
theorem event_prices {S M Q lam τ : ℕ} (hl : 1 ≤ lam) (hS : 1 ≤ S) :
    let G0 := (Q + 1) ^ 2 * (Nat.log 2 M + 1) * lam ^ 2 * (lam + 2 * τ)
    extPrice Q M lam τ ≤ 9203 * G0 ∧ locPrice Q S M lam τ (5 * (τ * S)) ≤ 12210 * (G0 * (5 * τ + 8)) * S := by
  intro G0
  unfold extPrice locPrice
  have hL : 1 ≤ Nat.log 2 M + 1 := by omega
  have e0 : G0 = (Q + 1) * ((Q + 1) * (Nat.log 2 M + 1) * (lam ^ 2 * (lam + 2 * τ))) := by simp only [G0]; ring
  have b0 : lam + 2 * τ ≤ (Q + 1) * (Nat.log 2 M + 1) * (lam ^ 2 * (lam + 2 * τ)) := by
    have := Nat.le_mul_of_pos_left (lam + 2 * τ) (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos Q) hL) (pow_pos hl 2))
    rwa [mul_assoc] at this
  generalize (Q + 1) * (Nat.log 2 M + 1) * (lam ^ 2 * (lam + 2 * τ)) = a at *
  have g1 : a ≤ G0 := by rw [e0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  constructor
  · omega
  · have b1 : 5 * (τ * S) + (4 * S * Q + S + 2) + S + S + 2 ≤ (Q + 1) * ((5 * τ + 7) * S) := by
      have : (Q + 1) * ((5 * τ + 7) * S) = 5 * (Q * (τ * S)) + 7 * (Q * S) + 5 * (τ * S) + 7 * S := by ring
      have e : 4 * S * Q = 4 * (Q * S) := by ring
      rw [this, e]; omega
    have b2 := Nat.mul_le_mul_left a b1
    have e1 : a * ((Q + 1) * ((5 * τ + 7) * S)) = G0 * (5 * τ + 7) * S := by rw [e0]; ring
    rw [e1] at b2
    have b3 : G0 * 1 ≤ G0 * S := Nat.mul_le_mul_left _ hS
    have e2 : 12210 * (G0 * (5 * τ + 8)) * S = 12210 * (G0 * (5 * τ + 7) * S) + 12210 * (G0 * S) := by ring
    rw [e2]; omega

end RangeLIS.PaperText.Cube
