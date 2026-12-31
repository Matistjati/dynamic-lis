import RangeLIS.Short.AlongText

/-!
# Short proof: the numbers of lem:along and lem:one-column, linear in the price for one element

The price `κ` of a helper for one element of a list is not `≲ 1` in the calculation (it grows with the depth of the recurrence), so the bounds have to be linear in it: `κ (1 + ℓ + ν + k + φ) + ρ` with a factor that depends only on the depths.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Short
open RangeLIS.Curve (Screen)

/-- `κ x + ρ`: the price `κ` for `x` elements and a fixed price. -/
def pay (κ x ρ : ℕ) : ℕ := κ * x + ρ

theorem pay_mono {κ x x' ρ ρ' : ℕ} (h : x ≤ x') (h' : ρ ≤ ρ') : pay κ x ρ ≤ pay κ x' ρ' := Nat.add_le_add (Nat.mul_le_mul_left _ h) h'

theorem up {κ : ℕ} (h : 1 ≤ κ) (x : ℕ) : x ≤ κ * x := Nat.le_mul_of_pos_left _ h

theorem linesC_lin {κ : ℕ} (hκ : 1 ≤ κ) (e N φ r : ℕ) : Curve.linesC e N κ φ (κ * r) ≤ κ * Curve.linesC e N 1 φ r := by
  unfold Curve.linesC
  have a := up hκ (e * (6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1)
  have e1 : e * (2 * (κ * (N + 2 * φ + 1) + κ * r) + 6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1 = κ * (e * (2 * (N + 2 * φ + 1 + r))) + (e * (6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1) := by ring
  have e2 : κ * (e * (2 * (1 * (N + 2 * φ + 1) + r) + 6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1) = κ * (e * (2 * (N + 2 * φ + 1 + r))) + κ * (e * (6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1) := by ring
  rw [e1, e2]; exact Nat.add_le_add_left a _

theorem fac_lin {κ : ℕ} (hκ : 1 ≤ κ) (W : ℕ) : OldRow.fac κ W ≤ κ * OldRow.fac 1 W := by
  unfold OldRow.fac
  calc _ ≤ 70 * ((κ + κ) * (W + 1) ^ 2) := by gcongr
    _ = _ := by ring

theorem pointsN_lin {κ : ℕ} (hκ : 1 ≤ κ) (K φ r d W n ν : ℕ) : pointsN K κ φ (κ * r) d W n ν ≤ κ * pointsN K 1 φ r d W n ν := by
  unfold pointsN
  set Y := n + (ν + d * (n + 2 * φ)) + 2 * K + W * (W * (9 * (2 * K)))
  have a := up hκ (ν + d * (n + 2 * φ) + 4 * n + 4)
  have b := linesC_lin hκ d n φ r
  have c : OldRow.fac κ W * Y ≤ κ * (OldRow.fac 1 W * Y) := (Nat.mul_le_mul_right Y (fac_lin hκ W)).trans (le_of_eq (by ring))
  have e : κ * (Curve.linesC d n 1 φ r + OldRow.fac 1 W * Y + ν + d * (n + 2 * φ) + 4 * n + 4) = κ * Curve.linesC d n 1 φ r + κ * (OldRow.fac 1 W * Y) + κ * (ν + d * (n + 2 * φ) + 4 * n + 4) := by ring
  rw [e]
  generalize κ * (ν + d * (n + 2 * φ) + 4 * n + 4) = x at *
  generalize κ * (OldRow.fac 1 W * Y) = y at *
  generalize κ * Curve.linesC d n 1 φ r = z at *
  omega

theorem solveN_lin {κ : ℕ} (hκ : 1 ≤ κ) (K φ r d W n ν : ℕ) : solveN K κ φ (κ * r) d W n ν ≤ κ * solveN K 1 φ r d W n ν := by
  unfold solveN
  have a := pointsN_lin hκ K φ r d W n ν
  have b := up hκ (n + 1)
  have e : κ * (pointsN K 1 φ r d W n ν + (2 * 1 + 1) * n + 1) = κ * pointsN K 1 φ r d W n ν + 2 * κ * n + κ * (n + 1) := by ring
  have e2 : (2 * κ + 1) * n = 2 * κ * n + n := by ring
  rw [e, e2]
  generalize κ * (n + 1) = x at *
  generalize κ * pointsN K 1 φ r d W n ν = y at *
  omega

theorem stepN_lin {κ : ℕ} (hκ : 1 ≤ κ) (K φ r d W N ν : ℕ) : stepN K κ φ (κ * r) d W N ν ≤ κ * stepN K 1 φ r d W N ν := by
  unfold stepN
  have a := solveN_lin hκ K φ r d W N (ν + N)
  have b := up hκ (4 * (ν + N) + 7 * N + 3)
  have e : κ * (1 * (N + 1) + r + solveN K 1 φ r d W N (ν + N) + 4 * (ν + N) + 7 * N + 3) = κ * (N + 1) + κ * r + κ * solveN K 1 φ r d W N (ν + N) + κ * (4 * (ν + N) + 7 * N + 3) := by ring
  rw [e]
  generalize κ * (4 * (ν + N) + 7 * N + 3) = x at *
  generalize κ * solveN K 1 φ r d W N (ν + N) = y at *
  omega

theorem runsN_lin {κ : ℕ} (hκ : 1 ≤ κ) (K φ r n d W l ν : ℕ) : runsN K κ φ (κ * r) n d W l ν ≤ κ * runsN K 1 φ r n d W l ν := by
  unfold runsN
  set N := manyN K φ l ν
  have a := solveN_lin hκ K φ r d W l ν
  have b : n * stepN K κ φ (κ * r) d W N ν ≤ κ * (n * stepN K 1 φ r d W N ν) := (Nat.mul_le_mul_left n (stepN_lin hκ K φ r d W N ν)).trans (le_of_eq (by ring))
  have c := up hκ (7 * l + 4 * ν + n * (3 * N + 3) + n * n * N + 2 * (n * N) + 5 * l + 5)
  have e : κ * (2 * solveN K 1 φ r d W l ν + 7 * l + 4 * ν + n * (stepN K 1 φ r d W N ν + 3 * N + 3) + n * n * N + 2 * (n * N) + 5 * l + 5) =
    2 * (κ * solveN K 1 φ r d W l ν) + κ * (n * stepN K 1 φ r d W N ν) + κ * (7 * l + 4 * ν + n * (3 * N + 3) + n * n * N + 2 * (n * N) + 5 * l + 5) := by ring
  have e2 : n * (stepN K κ φ (κ * r) d W N ν + 3 * N + 3) = n * stepN K κ φ (κ * r) d W N ν + n * (3 * N + 3) := by ring
  rw [e, e2]
  generalize κ * (7 * l + 4 * ν + n * (3 * N + 3) + n * n * N + 2 * (n * N) + 5 * l + 5) = x at *
  generalize κ * solveN K 1 φ r d W l ν = y at *
  generalize κ * (n * stepN K 1 φ r d W N ν) = z at *
  omega

/-- A price is at most `κ` times its quotient. -/
theorem price_quot {κ : ℕ} (hκ : 1 ≤ κ) (ρ : ℕ) : ∃ r, ρ ≤ κ * (r + 1) ∧ κ * r ≤ ρ :=
  ⟨ρ / κ, by have := Nat.div_add_mod ρ κ; have := Nat.mod_lt ρ hκ; rw [Nat.mul_add]; omega, Nat.mul_div_le ρ κ⟩

/-- The factor of all bounds, for the depth `w`. -/
def big (w : ℕ) : ℕ := 40000 * (w + 2) ^ 6

theorem lin_pay {κ x ρ c r : ℕ} (h : κ * r ≤ ρ) : κ * (c * (x + r)) ≤ c * pay κ x ρ := by
  unfold pay
  calc κ * (c * (x + r)) = c * (κ * x + κ * r) := by ring
    _ ≤ _ := by gcongr

theorem big_le {c e w : ℕ} (hc : c ≤ 40000) (he : e ≤ 6) : c * (w + 2) ^ e ≤ big w := Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) he)

/-- **lem:along (a), linear in `κ`.** -/
theorem pointsN_pay {κ : ℕ} (hκ : 1 ≤ κ) (K φ ρ w n ν : ℕ) : pointsN K κ φ ρ w w n ν ≤ big w * pay κ (2 + n + ν + K + φ) ρ := by
  obtain ⟨r, q, q'⟩ := price_quot hκ ρ
  set T := 2 + n + ν + K + φ + r with hT
  have t := up (κ := w + 2) (by omega) T
  have a := solveN_le (Λ := w + 2) (T := T) (K := K) (κ := 1) (φ := φ) (ρ := r + 1) (d := w) (W := w) (N := n) (ν := ν) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b : pointsN K κ φ ρ w w n ν ≤ κ * solveN K 1 φ (r + 1) w w n ν := by
    refine le_trans ?_ ((pointsN_lin hκ K φ (r + 1) w w n ν).trans (Nat.mul_le_mul_left _ (by unfold solveN; omega)))
    unfold pointsN Curve.linesC; gcongr
  refine b.trans ((Nat.mul_le_mul_left _ a).trans ?_)
  have c := lin_pay (x := 2 + n + ν + K + φ) (c := 5300 * (w + 2) ^ 5) q'
  exact le_trans (le_of_eq (by rw [hT]; ring)) (c.trans (Nat.mul_le_mul_right _ (big_le (by norm_num) (by norm_num))))

/-- **lem:along (b), linear in `κ`.** -/
theorem runsN_pay {κ : ℕ} (hκ : 1 ≤ κ) (K φ ρ w l ν : ℕ) : runsN K κ φ ρ w w w l ν ≤ big w * pay κ (2 + l + ν + K + φ) ρ := by
  obtain ⟨r, q, q'⟩ := price_quot hκ ρ
  set T := 2 + l + ν + K + φ + r with hT
  have t := up (κ := w + 2) (by omega) T
  have a := runsN_le (Λ := w + 2) (T := T) (K := K) (κ := 1) (φ := φ) (ρ := r + 1) (n := w) (d := w) (W := w) (l := l) (ν := ν) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b : runsN K κ φ ρ w w w l ν ≤ κ * runsN K 1 φ (r + 1) w w w l ν := by
    refine le_trans ?_ (runsN_lin hκ K φ (r + 1) w w w l ν)
    unfold runsN stepN solveN pointsN Curve.linesC; gcongr
  refine b.trans ((Nat.mul_le_mul_left _ a).trans ?_)
  have c := lin_pay (x := 2 + l + ν + K + φ) (c := 20000 * (w + 2) ^ 6) q'
  exact le_trans (le_of_eq (by rw [hT]; ring)) (c.trans (Nat.mul_le_mul_right _ (big_le (by norm_num) le_rfl)))

/-- The time of `oneColT` for `N` sites. -/
def colN (N κ φ ρ w : ℕ) : ℕ := w * (colC N w κ φ ρ κ + 3 * N + 3) + w * w * N + N + 3

theorem colC_lin {κ : ℕ} (hκ : 1 ≤ κ) (N e φ r : ℕ) : colC N e κ φ (κ * r) κ ≤ κ * colC N e 2 φ r 2 := by
  have h1 : Curve.linesC e N (κ + 1) φ (κ * r) ≤ κ * Curve.linesC e N 3 φ r := by
    unfold Curve.linesC
    have a := up hκ (e * (6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1)
    calc _ ≤ e * (2 * ((κ * 3) * (N + 2 * φ + 1) + κ * r) + 6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1 := by gcongr; omega
      _ = κ * (e * (2 * (3 * (N + 2 * φ + 1) + r))) + (e * (6 * (N + 2 * φ) + 6) + e * e * (N + 2 * φ) + 1) := by ring
      _ ≤ _ := (Nat.add_le_add_left a _).trans (le_of_eq (by ring))
  have h2 : Curve.linesC e N κ φ (κ * r) ≤ κ * Curve.linesC e N 2 φ r := (linesC_lin hκ e N φ r).trans (Nat.mul_le_mul_left _ (by unfold Curve.linesC; gcongr; norm_num))
  have h3 : (κ + 2) * (2 * (e * (N + 2 * φ))) ≤ κ * ((2 + 2) * (2 * (e * (N + 2 * φ)))) := (Nat.mul_le_mul_right _ (by omega : κ + 2 ≤ κ * 4)).trans (le_of_eq (by ring))
  have h4 := up hκ (4 * N + 3)
  unfold colC
  rw [show κ * (Curve.linesC e N (2 + 1) φ r + Curve.linesC e N 2 φ r + (2 + 2) * (2 * (e * (N + 2 * φ))) + 4 * N + 3) =
    κ * Curve.linesC e N 3 φ r + κ * Curve.linesC e N 2 φ r + κ * ((2 + 2) * (2 * (e * (N + 2 * φ)))) + κ * (4 * N + 3) by ring]
  generalize κ * (4 * N + 3) = x at *
  generalize κ * ((2 + 2) * (2 * (e * (N + 2 * φ)))) = y at *
  omega

/-- **lem:one-column, linear in `κ`.** -/
theorem colN_pay {κ : ℕ} (hκ : 1 ≤ κ) (N φ ρ w : ℕ) : colN N κ φ ρ w ≤ big w * pay κ (2 + N + φ) ρ := by
  obtain ⟨r, q, q'⟩ := price_quot hκ ρ
  set T := 2 + N + φ + r with hT
  have t := up (κ := w + 2) (by omega) T
  have a := oneC_le (Λ := w + 2) (T := T) (d := w) (e := w) (κ := 2) (φ := φ) (ρ := r + 1) (c := 2) (N := N) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b : colN N κ φ ρ w ≤ κ * (w * (colC N w 2 φ (r + 1) 2 + 3 * N + 3) + w * w * N + N + 3) := by
    have h : colC N w κ φ ρ κ ≤ κ * colC N w 2 φ (r + 1) 2 := le_trans (by unfold colC Curve.linesC; gcongr) (colC_lin hκ N w φ (r + 1))
    have h2 := up hκ (w * (3 * N + 3) + w * w * N + N + 3)
    unfold colN
    calc _ ≤ w * (κ * colC N w 2 φ (r + 1) 2 + 3 * N + 3) + w * w * N + N + 3 := by gcongr
      _ = κ * (w * colC N w 2 φ (r + 1) 2) + (w * (3 * N + 3) + w * w * N + N + 3) := by ring
      _ ≤ _ := (Nat.add_le_add_left h2 _).trans (le_of_eq (by ring))
  refine b.trans ((Nat.mul_le_mul_left _ a).trans ?_)
  have c := lin_pay (x := 2 + N + φ) (c := 256 * (w + 2) ^ 4) q'
  exact le_trans (le_of_eq (by rw [hT]; ring)) (c.trans (Nat.mul_le_mul_right _ (big_le (by norm_num) (by norm_num))))

end RangeLIS.Short.Grp
