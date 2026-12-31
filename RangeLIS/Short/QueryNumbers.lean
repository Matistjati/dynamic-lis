import RangeLIS.Short.QueryBill

/-!
# lem:query: powers of the logarithm

**Paper:** `sec:model`: "`≲` hides factors `L^{O(1)}`".

* `ask_poly`: the price of a question is `≤ 380 T³ K² X`, if all prices of the library are `≤ T` and `ℓ_* ≤ X`.
* `few_units`: `T` is a power of `L(n)` that depends only on the exponent of `ω`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open RangeLIS.Curve (linesC sumGood)
open RangeLIS.Curve.Rates (rc selBuild)
open RangeLIS.BelowHalf.Sel (movedCost)
open RangeLIS.Curve.Text (L six_le one_le_pow pow_mono)
open DynLIS.CubeOuter (lg)

/-- All prices of the library at once. -/
structure Under (n ω T : ℕ) : Prop where
  one : 6 ≤ T
  w : ω ≤ T
  d : 2 * L n ≤ T
  sum : sumGood.1.unit n ω ≤ T
  moved : movedCost n (rc n ω) ≤ T
  sel : selU n ω ≤ T

theorem lines_poly {T K X d u F ρ : ℕ} (T1 : 6 ≤ T) (K1 : 1 ≤ K) (X1 : 1 ≤ X) (hd : d ≤ T) (hu : u ≤ T) (hF : F ≤ 3 * (K * X)) (hρ : ρ ≤ 2 * (T * (K * K * X))) : linesC d 1 (u + K + 2) F ρ ≤ 131 * (T * T * (K * K * X)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = K * K * X := ⟨_, rfl⟩
  have KX : K * X ≤ Z := by rw [hZ, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ K1
  have Z1 : 1 ≤ K * X := Nat.mul_pos K1 X1
  rw [← hZ] at hρ ⊢
  have a1 : u + K + 2 ≤ 4 * (T * K) := by nlinarith [Nat.mul_le_mul T1 K1, Nat.mul_le_mul_left T K1, Nat.mul_le_mul_right K T1]
  have a2 : 1 + 2 * F + 1 ≤ 8 * (K * X) := by omega
  have a3 : (u + K + 2) * (1 + 2 * F + 1) ≤ 32 * (T * Z) := by
    calc _ ≤ 4 * (T * K) * (8 * (K * X)) := Nat.mul_le_mul a1 a2
      _ = 32 * (T * Z) := by rw [hZ]; ring
  have TZ : Z ≤ T * Z := Nat.le_mul_of_pos_left _ (by omega)
  have b1 : 2 * ((u + K + 2) * (1 + 2 * F + 1) + ρ) + 6 * (1 + 2 * F) + 6 ≤ 122 * (T * Z) := by omega
  have b2 : d * (2 * ((u + K + 2) * (1 + 2 * F + 1) + ρ) + 6 * (1 + 2 * F) + 6) ≤ 122 * (T * T * Z) := by
    calc _ ≤ T * (122 * (T * Z)) := Nat.mul_le_mul hd b1
      _ = _ := by ring
  have b3 : d * d * (1 + 2 * F) ≤ 8 * (T * T * Z) := by
    calc _ ≤ T * T * (8 * Z) := Nat.mul_le_mul (Nat.mul_le_mul hd hd) (by omega)
      _ = _ := by ring
  have TT : 1 ≤ T * T * Z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  unfold linesC; omega

theorem ask_poly {n ω T K X ℓ φ ρ : ℕ} (h : Under n ω T) (K1 : 1 ≤ K) (X1 : 1 ≤ X) (hℓ : ℓ ≤ X) (hφ : φ ≤ K * X) (hρ : ρ ≤ K * K * X) : askC n ω ℓ K ℓ φ ρ ≤ 380 * (T * T * T * (K * K * X)) := by
  obtain ⟨T1, hw, hd, hu, hm, -⟩ := h
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = K * K * X := ⟨_, rfl⟩
  have KX : K * X ≤ Z := by rw [hZ, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ K1
  have XK : X ≤ K * X := Nat.le_mul_of_pos_left _ K1
  have KK : K ≤ K * X := Nat.le_mul_of_pos_right _ X1
  have KX1 : 1 ≤ K * X := Nat.mul_pos K1 X1
  have F : 2 * ℓ + φ ≤ 3 * (K * X) := by omega
  have uc : sumGood.1.unit n ω * ℓ + ρ ≤ 2 * (T * (K * K * X)) := by
    rw [← hZ] at hρ ⊢
    have h1 : sumGood.1.unit n ω * ℓ ≤ T * Z := Nat.mul_le_mul hu (by omega)
    have h2 : Z ≤ T * Z := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have li := lines_poly T1 K1 X1 hd hu F uc
  rw [← hZ] at hρ li ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = T * T * Z := ⟨_, rfl⟩
  have TZ : 6 * Z ≤ T * Z := Nat.mul_le_mul_right _ T1
  have TY : 6 * (T * Z) ≤ Y := by rw [hY, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ T1
  have T_Z : T ≤ T * Z := Nat.le_mul_of_pos_right _ (by omega)
  rw [← hY] at li
  have s1 : (2 * (1 + movedCost n (rc n ω)) + 1) * (2 * (2 * L n * (1 + 2 * (2 * ℓ + φ)))) ≤ 70 * Y := by
    calc _ ≤ 5 * T * (2 * (T * (7 * Z))) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (by omega)))
      _ = _ := by rw [hY]; ring
  have layer : layerC n (2 * L n) ω K ℓ φ ρ ≤ 333 * Y := by unfold layerC; omega
  have s2 : (2 * K + 2 * ω + 4) * (ℓ + 1) ≤ 16 * (T * Z) := by
    have a1 : 2 * K + 2 * ω + 4 ≤ 8 * (T * K) := by nlinarith [Nat.mul_le_mul_left T K1, Nat.mul_le_mul_right K T1]
    calc _ ≤ 8 * (T * K) * (2 * X) := Nat.mul_le_mul a1 (by omega)
      _ = 16 * (T * (K * X)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ KX)
  have one : oneC n ω ℓ K ℓ φ ρ ≤ 360 * Y := by unfold oneC; omega
  obtain ⟨V, hV⟩ : ∃ V, V = T * T * T * Z := ⟨_, rfl⟩
  have YV : 6 * Y ≤ V := by
    rw [hV, hY]; calc _ ≤ T * (T * T * Z) := Nat.mul_le_mul_right _ T1
      _ = _ := by ring
  have o : ω * oneC n ω ℓ K ℓ φ ρ ≤ 360 * V := by
    calc _ ≤ T * (360 * Y) := Nat.mul_le_mul hw one
      _ = _ := by rw [hV, hY]; ring
  have t1 : (ω + 1) * (ω * ω) ≤ 2 * V := by
    calc _ ≤ 2 * T * (T * T) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hw hw)
      _ = 2 * (T * T * T * 1) := by ring
      _ ≤ _ := by rw [hV]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have t2 : (ω + 1) * (ℓ + 1) ≤ 4 * (T * Z) := by
    calc _ ≤ 2 * T * (2 * Z) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  rw [← hV]
  unfold askC; omega

theorem save_poly {n ω T : ℕ} (h : Under n ω T) : saveC n ω ≤ 20 * (T * T * T) := by
  obtain ⟨T1, hw, hd, -, -, hs⟩ := h
  have T2 : 6 * T ≤ T * T := Nat.mul_le_mul_right _ T1
  have T3 : 6 * (T * T) ≤ T * T * T := by rw [Nat.mul_comm 6]; exact Nat.mul_le_mul_left _ T1
  have a : ω * (2 * ω + 2) + 1 ≤ 4 * (T * T) := by
    have : ω * (2 * ω + 2) ≤ T * (2 * T + 2) := Nat.mul_le_mul hw (by omega)
    have e : T * (2 * T + 2) = 2 * (T * T) + 2 * T := by ring
    omega
  have b : (selU n ω + 1) * (ω * (2 * ω + 2) + 1) ≤ 8 * (T * T * T) := by
    calc _ ≤ 2 * T * (4 * (T * T)) := Nat.mul_le_mul (by omega) a
      _ = _ := by ring
  unfold saveC recC; omega

theorem moved_poly {n l w : ℕ} (six : 6 ≤ l) (h : lg n ≤ l) (w1 : 1 ≤ w) : movedCost n (rc n w) ≤ w * l ^ 8 := by
  unfold movedCost rc
  generalize lg n = g at h
  have lw : l ≤ l * w := Nat.le_mul_of_pos_right _ w1
  have wl : 6 * w ≤ l * w := Nat.mul_le_mul_right _ six
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 4 * (l * w) := ⟨_, rfl⟩
  have k : w + (g * (w + 1) + 1) ≤ Y := by
    have : g * (w + 1) ≤ l * (w + 1) := Nat.mul_le_mul_right _ h
    have e : l * (w + 1) = l * w + l := by ring
    omega
  generalize w + (g * (w + 1) + 1) = κ at k
  have lY : 6 * Y ≤ l * Y := Nat.mul_le_mul_right _ six
  have lY' : l ≤ l * Y := Nat.le_mul_of_pos_right _ (by omega)
  have a1 : g * (κ + 1) ≤ l * Y + l := by
    calc _ ≤ l * (Y + 1) := Nat.mul_le_mul h (by omega)
      _ = _ := by ring
  have ll : 6 * l ≤ l * l := Nat.mul_le_mul_right _ six
  have a2 : g * (g + 2) + 4 ≤ 3 * (l * l) := by
    have : g * (g + 2) ≤ l * (l + 2) := Nat.mul_le_mul h (by omega)
    have e : l * (l + 2) = l * l + 2 * l := by ring
    omega
  have a3 : (2 * κ + 1) * (2 * (g + 1) * (g * (g + 2) + 4)) ≤ 36 * (l * l * l * Y) := by
    calc _ ≤ 3 * Y * (4 * l * (3 * (l * l))) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) a2)
      _ = _ := by ring
  have a4 : l * Y ≤ l * l * l * Y := Nat.mul_le_mul_right _ (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by nlinarith))
  have a5 : κ + (g * (κ + 1) + 1) + (2 * κ + 1) * (2 * (g + 1) * (g * (g + 2) + 4)) ≤ 40 * (l * l * l * Y) := by omega
  have c : 160 ≤ l ^ 4 := (by norm_num : 160 ≤ 6 ^ 4).trans (Nat.pow_le_pow_left six 4)
  calc _ ≤ 40 * (l * l * l * Y) := a5
    _ = 160 * (w * l ^ 4) := by rw [hY]; ring
    _ ≤ l ^ 4 * (w * l ^ 4) := Nat.mul_le_mul_right _ c
    _ = _ := by ring

/-- **One power for all prices.** -/
theorem few_units (a : ℕ) : ∃ p, ∀ n, Under n (L n ^ a) (L n ^ p) := by
  refine ⟨sumGood.1.c + sumGood.1.e + a + 1 + (selBuild.1.c + selBuild.1.e + a + 1) + (a + 8) + 2, fun n => ?_⟩
  have six := six_le n
  have lgn : lg n ≤ L n := Curve.Text.lg_le_L n
  obtain ⟨l, hl⟩ : ∃ l, l = L n := ⟨_, rfl⟩
  have up : ∀ {q}, q ≤ sumGood.1.c + sumGood.1.e + a + 1 + (selBuild.1.c + selBuild.1.e + a + 1) + (a + 8) + 2 → L n ^ q ≤ L n ^ (sumGood.1.c + sumGood.1.e + a + 1 + (selBuild.1.c + selBuild.1.e + a + 1) + (a + 8) + 2) := fun h => pow_mono n h
  refine ⟨six.trans ((pow_one (L n)).ge.trans (up (by omega))), up (by omega), ?_, (Curve.Text.unit_le _ lgn le_rfl).trans (up (by omega)), ?_, (Curve.Text.unit_le _ lgn le_rfl).trans (up (by omega))⟩
  · refine le_trans ?_ (up (q := 2) (by omega))
    rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  · refine le_trans ?_ (up (q := a + 8) (by omega))
    have w1 := one_le_pow n a
    rw [pow_add]
    generalize L n ^ a = w at *
    rw [← hl] at six lgn ⊢
    exact moved_poly six lgn w1

end RangeLIS.Short.Query
