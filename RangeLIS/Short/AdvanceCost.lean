import RangeLIS.Short.AdvanceLast

/-!
# Short proof: the time of lem:advance in powers of `L`

**Paper:** `lem:advance`: "Line 4 of *Save* takes `≲ (1 + p) g k`".  `advance_text`: the explicit numbers of `advance_stores` are `≲ (1 + p) t k` and the sizes of the marked layers.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve (Text.six_le Text.pow_mono Text.unit_le Text.lg_le_L)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)

theorem advance_sum {Z A B B' E Q' p t k S : ℕ} (hZ : 1 ≤ Z) (hA : A ≤ 315 * Z) (hB : B ≤ 14 * Z) (hB' : B' ≤ 6 * Z) (hE : Q' * E ≤ 13 * Z) (hQ : Q' ≤ Z) (t1 : 1 ≤ t) (k1 : 1 ≤ k) :
    Z * S + p * (t * (A * k) + B * k) + t * (B' * k) + Q' * (p * (E * k) + 1) + 2 ≤ 342 * Z * ((1 + p) * (t * k) + S) := by
  obtain ⟨T, eT⟩ : ∃ T, T = t * k := ⟨_, rfl⟩
  have kT : k ≤ T := by rw [eT]; exact Nat.le_mul_of_pos_left _ t1
  have T1 : 1 ≤ T := k1.trans kT
  have a1 : t * (A * k) ≤ 315 * Z * T := by
    calc _ = A * (t * k) := by ring
      _ ≤ _ := by rw [← eT]; exact Nat.mul_le_mul_right _ hA
  have a2 : B * k ≤ 14 * Z * T := Nat.mul_le_mul hB kT
  have a3 : t * (B' * k) ≤ 6 * Z * T := by
    calc _ = B' * (t * k) := by ring
      _ ≤ _ := by rw [← eT]; exact Nat.mul_le_mul_right _ hB'
  have a4 : Q' * (p * (E * k)) ≤ 13 * Z * (p * T) := by
    calc _ = Q' * E * (p * k) := by ring
      _ ≤ _ := Nat.mul_le_mul hE (Nat.mul_le_mul_left _ kT)
  have a5 : p * (t * (A * k) + B * k) ≤ p * (329 * Z * T) := Nat.mul_le_mul_left _ (by
    have : 329 * Z * T = 315 * Z * T + 14 * Z * T := by ring
    omega)
  have a6 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ T1
  have e1 : p * (329 * Z * T) = 329 * (Z * (p * T)) := by ring
  have e2 : 13 * Z * (p * T) = 13 * (Z * (p * T)) := by ring
  have e3 : 6 * Z * T = 6 * (Z * T) := by ring
  have e4 : 342 * Z * ((1 + p) * T + S) = 342 * (Z * T) + 342 * (Z * (p * T)) + 342 * (Z * S) := by ring
  rw [← eT, e4, mul_add Q', mul_one]
  omega

theorem advance_text (P Q : Price) (q K lam : ℕ) : ∃ m, ∀ n t k p S : ℕ, 1 ≤ t → 1 ≤ k →
    L n ^ q * S + p * (t * ((14 * (L n ^ K + 1) * L n ^ lam + 301 * (L n ^ K + 1) ^ 5 * (P.unit n (L n ^ K) + 1)) * k) + 14 * (L n ^ K + 1) * k) + t * (6 * (L n ^ K + 1) ^ 3 * k) + Q.unit (n + (n + 1) * (n + 1)) 0 * (p * (13 * L n ^ K * k) + 1) + 2 ≤
      L n ^ m * ((1 + p) * (t * k) + S) := by
  obtain ⟨β, hβ⟩ := LegRects.unit_square Q
  obtain ⟨x, ex⟩ : ∃ x, x = K + lam + q + β + (P.c + P.e + K + 1) + 1 := ⟨_, rfl⟩
  refine ⟨4 + x * 6, fun n t k p S t1 k1 => ?_⟩
  have L6 := Text.six_le n
  have one : ∀ c, 1 ≤ L n ^ c := fun c => Nat.one_le_pow _ _ (by omega)
  have suc : ∀ c, c + 1 ≤ x → L n ^ c + 1 ≤ L n ^ x := fun c h => by
    have := one c
    calc _ ≤ L n ^ c * L n := by nlinarith
      _ = L n ^ (c + 1) := (pow_succ _ _).symm
      _ ≤ _ := Text.pow_mono _ h
  set z := L n ^ x with ez
  have z1 : 1 ≤ z := one x
  have hK := suc K (by omega)
  have hl : L n ^ lam ≤ z := (Nat.le_succ _).trans (suc lam (by omega))
  have hq : L n ^ q ≤ z := (Nat.le_succ _).trans (suc q (by omega))
  have hP : P.unit n (L n ^ K) + 1 ≤ z := (Nat.add_le_add_right (Text.unit_le (a := K) P (Text.lg_le_L n) le_rfl) 1).trans (suc _ (by omega))
  have hQ : Q.unit (n + (n + 1) * (n + 1)) 0 ≤ z := (hβ n _ (by nlinarith)).trans ((Nat.le_succ _).trans (suc β (by omega)))
  have pz : ∀ j ≤ 6, z ^ j ≤ z ^ 6 := fun j h => Nat.pow_le_pow_right z1 h
  have p1 := pz 1 (by norm_num)
  rw [pow_one] at p1
  have p2 := pz 2 (by norm_num)
  have p3 := pz 3 (by norm_num)
  have b1 : 14 * (L n ^ K + 1) * L n ^ lam + 301 * (L n ^ K + 1) ^ 5 * (P.unit n (L n ^ K) + 1) ≤ 315 * z ^ 6 := by
    calc _ ≤ 14 * z * z + 301 * z ^ 5 * z := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hl) (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 5)) hP)
      _ = 14 * z ^ 2 + 301 * z ^ 6 := by ring
      _ ≤ _ := by omega
  have b2 : 14 * (L n ^ K + 1) ≤ 14 * z ^ 6 := Nat.mul_le_mul_left _ (hK.trans p1)
  have b3 : 6 * (L n ^ K + 1) ^ 3 ≤ 6 * z ^ 6 := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hK 3).trans p3)
  have b4 : Q.unit (n + (n + 1) * (n + 1)) 0 * (13 * L n ^ K) ≤ 13 * z ^ 6 := by
    calc _ ≤ z * (13 * z) := Nat.mul_le_mul hQ (Nat.mul_le_mul_left _ (by omega))
      _ = 13 * z ^ 2 := by ring
      _ ≤ _ := by omega
  have key := advance_sum (S := S) (p := p) (Nat.one_le_pow 6 z z1) b1 b2 b3 b4 (hQ.trans p1) t1 k1
  have c : 342 * z ^ 6 ≤ L n ^ (4 + x * 6) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left L6 4))
  refine le_trans ?_ (key.trans (Nat.mul_le_mul_right _ c))
  have := Nat.mul_le_mul_right S (hq.trans p1)
  omega

end RangeLIS.Short
