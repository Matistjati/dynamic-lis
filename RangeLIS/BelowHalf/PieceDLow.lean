module

public import RangeLIS.BelowHalf.ReplayPush
public import RangeLIS.BelowHalf.ScaleNat

/-!
# Range LIS with both operations below `√n`: the prices of an outer low term (arithmetic only)

`T`, `D`, `W` as in `ScaleNat.lean`; at most `25 R` pieces, height at most `513 W`; `κ` is the price of one reading and at least two logarithms.

* `sweep_price`: a capture takes at most `15500 κ ^ 2 R W` steps.
* **`low_prices`**: with one unit `20000 κ ^ 2`: a phase takes `T` units on average, the construction from `m` points `m + R W`, a query `T`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open scoped Scale
open DynLIS.CubeOuter (lg)

variable {κ N R g : ℕ}

theorem sweep_price (hκ : 2 * lg N + 3 ≤ κ) (hR : 2 ≤ R) (hg : g ≤ 25 * R) : sweepCost κ N g (513 * W⟮R⟯) + g + κ + 2 ≤ 15500 * κ ^ 2 * (R * W⟮R⟯) := by
  have R1 : 1 ≤ W⟮R⟯ := Nat.one_le_pow _ _ (by omega)
  have a : (2 * κ + 1) * (g + 1) + lg N * (κ + 1) + 3 ≤ 26 * κ ^ 2 * R := by
    have h1 : (2 * κ + 1) * (g + 1) ≤ (2 * κ + 1) * (25 * R + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : lg N * (κ + 1) * 2 ≤ κ * (κ + 1) := by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 1 ≤ lg N := by unfold DynLIS.CubeOuter.lg; omega
    obtain ⟨k, rfl⟩ : ∃ k, κ = k + 5 := ⟨κ - 5, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 := ⟨R - 2, by omega⟩
    nlinarith [Nat.zero_le (k * r), Nat.zero_le (k ^ 2 * r)]
  have b : 513 * W⟮R⟯ + 1 ≤ 514 * W⟮R⟯ := by omega
  have c : sweepCost κ N g (513 * W⟮R⟯) ≤ 13364 * κ ^ 2 * (R * W⟮R⟯) := by
    unfold sweepCost
    calc _ ≤ (26 * κ ^ 2 * R) * (514 * W⟮R⟯) := Nat.mul_le_mul a b
      _ = _ := by ring
  have k0 : 1 ≤ κ := by omega
  have k2 : κ ≤ κ ^ 2 := Nat.le_self_pow (by norm_num) _
  have r2 : R ≤ R * W⟮R⟯ := Nat.le_mul_of_pos_right _ R1
  have q1 : κ ^ 2 ≤ κ ^ 2 * (R * W⟮R⟯) := Nat.le_mul_of_pos_right _ (by omega)
  have q2 : R * W⟮R⟯ ≤ κ ^ 2 * (R * W⟮R⟯) := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : 13364 * κ ^ 2 * (R * W⟮R⟯) = 13364 * (κ ^ 2 * (R * W⟮R⟯)) := by ring
  have e2 : 15500 * κ ^ 2 * (R * W⟮R⟯) = 15500 * (κ ^ 2 * (R * W⟮R⟯)) := by ring
  omega

/-- The price of a new installation, by the lifetime of a piece. -/
theorem fresh_price (hR : 2 ≤ R) (hg : g ≤ 25 * R) : fresh κ T⟮R⟯ 1 g ≤ 36 * κ * T⟮R⟯ * T⟮R⟯ := by
  obtain ⟨-, -, R5, R6⟩ := Scale.below_T hR
  have h : (1 + 1) * (g + 1) ≤ 2 * T⟮R⟯ ^ 2 := by nlinarith
  unfold fresh
  calc _ ≤ 12 * κ * (T⟮R⟯ ^ 2 + 2 * T⟮R⟯ ^ 2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
    _ = _ := by ring

theorem low_prices (hκ : 2 * lg N + 3 ≤ κ) (hR : 2 ≤ R) (hg : g ≤ 25 * R) :
    Low.rate κ N T⟮R⟯ D⟮R⟯ g (513 * W⟮R⟯) ≤ 20000 * κ ^ 2 * T⟮R⟯ ∧
    (∀ m, 40 * κ * (m + (25 * R + 1) * (T⟮R⟯ + 2)) + sweepCost κ N g (513 * W⟮R⟯) ≤ 20000 * κ ^ 2 * (m + R * W⟮R⟯)) ∧
    7 * κ * ((g + 1) * D⟮R⟯) ≤ 20000 * κ ^ 2 * T⟮R⟯ := by
  have s := sweep_price hκ hR hg
  have f := fresh_price (κ := κ) hR hg
  have k0 : 1 ≤ κ := by omega
  have k2 : κ ≤ κ ^ 2 := Nat.le_self_pow (by norm_num) _
  obtain ⟨-, -, g5, R6⟩ := Scale.below_T hR
  have e6 : R * D⟮R⟯ = T⟮R⟯ := by ring
  have e11 : R * W⟮R⟯ = D⟮R⟯ * T⟮R⟯ := by ring
  have u1 : κ * T⟮R⟯ ≤ κ ^ 2 * T⟮R⟯ := Nat.mul_le_mul_right _ k2
  have u2 : T⟮R⟯ ≤ κ * T⟮R⟯ := Nat.le_mul_of_pos_left _ k0
  refine ⟨?_, fun m => ?_, ?_⟩
  · have a1 : 9 * κ * (T⟮R⟯ + 2 * (g + 1)) ≤ 9 * κ * (8 * T⟮R⟯) := Nat.mul_le_mul_left _ (by omega)
    have a2 : fresh κ T⟮R⟯ 1 g / T⟮R⟯ ≤ 36 * κ * T⟮R⟯ := Nat.div_le_of_le_mul (by rw [Nat.mul_comm T⟮R⟯]; exact f)
    have a3 : fresh κ T⟮R⟯ 1 g / ((T⟮R⟯ + 1) / 2) ≤ 72 * κ * T⟮R⟯ := by
      refine Nat.div_le_of_le_mul (f.trans ?_)
      calc _ = 36 * κ * T⟮R⟯ * T⟮R⟯ := rfl
        _ ≤ 36 * κ * T⟮R⟯ * (2 * ((T⟮R⟯ + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have a4 : (sweepCost κ N g (513 * W⟮R⟯) + g + κ + 2) / D⟮R⟯ ≤ 15500 * κ ^ 2 * T⟮R⟯ :=
      Nat.div_le_of_le_mul (s.trans (le_of_eq (by rw [e11]; ring)))
    have e1 : 5 * κ * (T⟮R⟯ + 2 * (g + 1)) + 4 * κ * (T⟮R⟯ + 2 * (g + 1)) = 9 * κ * (T⟮R⟯ + 2 * (g + 1)) := by ring
    have e2 : 9 * κ * (8 * T⟮R⟯) = 72 * (κ * T⟮R⟯) := by ring
    have e3 : 36 * κ * T⟮R⟯ = 36 * (κ * T⟮R⟯) := by ring
    have e4 : 72 * κ * T⟮R⟯ = 72 * (κ * T⟮R⟯) := by ring
    have e5 : 15500 * κ ^ 2 * T⟮R⟯ = 15500 * (κ ^ 2 * T⟮R⟯) := by ring
    have e7 : 20000 * κ ^ 2 * T⟮R⟯ = 20000 * (κ ^ 2 * T⟮R⟯) := by ring
    unfold Low.rate
    rw [e1, e7]
    omega
  · have b1 : (25 * R + 1) * (T⟮R⟯ + 2) ≤ 13 * (R * W⟮R⟯) := by
      have r4 : 4 ≤ R ^ 2 := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_left hR 2
      calc _ ≤ (26 * R) * (2 * T⟮R⟯) := Nat.mul_le_mul (by omega) (by omega)
        _ = 52 * (R * T⟮R⟯) := by ring
        _ ≤ (13 * R ^ 2) * (R * T⟮R⟯) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have b2 : 40 * κ * (m + (25 * R + 1) * (T⟮R⟯ + 2)) ≤ 40 * κ ^ 2 * (m + 13 * (R * W⟮R⟯)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ k2) (Nat.add_le_add_left b1 _)
    have e1 : 40 * κ ^ 2 * (m + 13 * (R * W⟮R⟯)) = 40 * (κ ^ 2 * m) + 520 * (κ ^ 2 * (R * W⟮R⟯)) := by ring
    have e2 : 15500 * κ ^ 2 * (R * W⟮R⟯) = 15500 * (κ ^ 2 * (R * W⟮R⟯)) := by ring
    have e3 : 20000 * κ ^ 2 * (m + R * W⟮R⟯) = 20000 * (κ ^ 2 * m) + 20000 * (κ ^ 2 * (R * W⟮R⟯)) := by ring
    rw [e3]
    omega
  · calc _ ≤ 7 * κ * ((26 * R) * D⟮R⟯) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 182 * (κ * T⟮R⟯) := by rw [Nat.mul_assoc 26, e6]; ring
      _ ≤ 20000 * (κ ^ 2 * T⟮R⟯) := by omega
      _ = _ := by ring

end RangeLIS.BelowHalf.Route
