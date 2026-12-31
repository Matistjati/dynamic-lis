import RangeLIS.Short.LowSide
import RangeLIS.Short.LowTotal
import RangeLIS.Short.CellsPart

/-!
# Short proof, low calculations, 13: **`low_ok'`**

**Paper:** `lem:prices`, `sec:finish` for one low rectangle.

* `low_with`: for each program for thm:calc and each program for lem:inputs that keep their statements, `lowWith V kit` keeps `LowOk'`;
* `low_ok'`: the same for the programs of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L six_le)

/-- All numbers of the end below one power. -/
theorem low_sum (n a a' a₂ : ℕ) : 37 + 4 * L n ^ a + 15 * L n ^ a' * Curve.Sample.bins n ≤ L n ^ (a + a' + a₂ + 14) ∧
    5 + 3 * stepQ n a a' + (15 * L n ^ a' * Curve.Sample.bins n + 6 * L n ^ a₂ * Curve.Sample.bins n) ≤ L n ^ (a + a' + a₂ + 14) ∧ L n ^ a' ≤ L n ^ (a + a' + a₂ + 14) := by
  have six := six_le n
  have hb := bins_le n
  obtain ⟨x, hx⟩ : ∃ x, x = L n ^ a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = L n ^ a' := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = L n ^ a₂ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = L n ^ 10 := ⟨_, rfl⟩
  have x1 : 1 ≤ x := by rw [hx]; exact L_pos _ _
  have y1 : 1 ≤ y := by rw [hy]; exact L_pos _ _
  have z1 : 1 ≤ z := by rw [hz]; exact L_pos _ _
  have t1 : 1 ≤ t := by rw [ht]; exact L_pos _ _
  have l4 : 1296 ≤ L n ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left six 4)
  obtain ⟨m, hm⟩ : ∃ m, m = x * y * z * t := ⟨_, rfl⟩
  have e : L n ^ (a + a' + a₂ + 14) = m * L n ^ 4 := by rw [hm, hx, hy, hz, ht, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have xy : 1 ≤ x * y := Nat.mul_pos x1 y1
  have h1 : x ≤ m := by rw [hm]; calc x = x * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h2 : y * t ≤ m := by rw [hm]; calc y * t = 1 * y * 1 * t := by ring
      _ ≤ _ := by gcongr
  have h3 : z * t ≤ m := by rw [hm]; calc z * t = 1 * 1 * z * t := by ring
      _ ≤ _ := by gcongr
  have h4 : y ≤ y * t := Nat.le_mul_of_pos_right _ t1
  have b1 : 15 * y * Curve.Sample.bins n ≤ 15 * (y * t) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [ht]; exact hb))
  have b2 : 6 * z * Curve.Sample.bins n ≤ 6 * (z * t) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [ht]; exact hb))
  have big : m * 1296 ≤ m * L n ^ 4 := Nat.mul_le_mul_left _ l4
  unfold stepQ
  rw [e, ← hx, ← hy, ← hz]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **lem:prices for a low rectangle**, for all programs that solve the calculation and prepare the inputs. -/
theorem low_with (V : Solvers) (TC : ∀ b a, ∃ m, CalcOk b a m V.screen) (TI : ∀ b, ∃ aI, InputOk b aI V.input) (kit : LowKit) (hk : kit.Ok) : LowOk' (lowWith V kit) := by
  classical
  intro b
  obtain ⟨a₀, h0⟩ := low_laws kit hk b
  obtain ⟨a₂, hov⟩ := over_ok
  have hov : OverOk a₂ := hov
  obtain ⟨aI, hI⟩ := TI b
  refine ⟨a₀ + a₂ + 1, fun a a₁ => ?_⟩
  obtain ⟨a', -, Inv, hl⟩ := h0 (max a a₁)
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = max a a₁ := ⟨_, rfl⟩
  rw [← hA₀] at hl
  obtain ⟨m, hm⟩ : ∃ m, m = A₀ + a' + 1 := ⟨_, rfl⟩
  obtain ⟨κ, hC⟩ := TC b m
  obtain ⟨q, hq⟩ := calc_fits κ
  refine ⟨(aI + 1 + q) + (A₀ + a' + a₂ + 14), fun n H h K K' n2 K1 hK' A D hA hD => ?_⟩
  have six := six_le n
  obtain ⟨l1, l2, -⟩ := low_sum n A₀ a' a₂
  have pw : L n ^ ((aI + 1 + q) + (A₀ + a' + a₂ + 14)) = L n ^ (aI + 1 + q) * L n ^ (A₀ + a' + a₂ + 14) := pow_add _ _ _
  have KA : 4 * L n ^ aI * K * L n ^ q ≤ K' := by
    refine le_trans ?_ hK'
    rw [pw, pow_add, pow_add, pow_one]
    calc 4 * L n ^ aI * K * L n ^ q ≤ L n * L n ^ aI * K * L n ^ q := by gcongr; omega
      _ = K * (L n ^ aI * L n * L n ^ q * 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (L_pos _ _))
  have KB : L n ^ (A₀ + a' + a₂ + 14) * K ≤ K' := le_trans (by rw [pw, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (L_pos _ _))) hK'
  have up : ∀ {c B : ℕ}, c ≤ L n ^ (A₀ + a' + a₂ + 14) → c * (K * B) ≤ K' * B := fun {c B} hc => by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hc).trans KB)
  have s1 : L n ^ a₀ + L n ^ a₂ ≤ L n ^ (a₀ + a₂ + 1) := by
    have h1 : L n ^ a₀ ≤ L n ^ (a₀ + a₂) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : L n ^ a₂ ≤ L n ^ (a₀ + a₂) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ]
    have : L n ^ (a₀ + a₂) * 6 ≤ L n ^ (a₀ + a₂) * L n := Nat.mul_le_mul_left _ six
    omega
  have m1 : 1 + 2 * L n ^ A₀ ≤ L n ^ m := by
    have h1 : L n ^ A₀ ≤ L n ^ (A₀ + a') := Nat.pow_le_pow_right (by omega) (by omega)
    have := L_pos n A₀
    rw [hm, pow_succ]
    have : L n ^ (A₀ + a') * 6 ≤ L n ^ (A₀ + a') * L n := Nat.mul_le_mul_left _ six
    omega
  have m2 : L n ^ a' ≤ L n ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨fun W r R U => ?_, fun W r R U k hk => ?_, fun W r R U k hk => ?_⟩
  all_goals
    have en : W.n = n := R.size
    have Y := low_ctx hl (by omega : a ≤ A₀) (by omega : a₁ ≤ A₀) n2 K1 hA hD R U.1 U.2.1 U.2.2.1 U.2.2.2.1.2 U.2.2.2.2
    have x1 : 1 ≤ r.G.x := U.2.2.2.1.1
  · have t := low_birth_le Y x1
    rw [en] at t
    exact t.trans (up l1)
  · have t := low_run_le Y x1 hk hov V
    rw [en] at t
    exact t.trans (up l2)
  · intro e
    obtain ⟨st, last, e1, S⟩ := low_playing Y hov V hk
    rw [e1]
    subst en
    by_cases f : r.fin k
    · have G := side_done (V := V) Y hk S f
      simp only [f, ite_true] at G ⊢
      exact G.larger s1 s1 (Nat.mul_le_mul_right _ s1) (Nat.mul_le_mul_right _ s1)
    · have G := side_open (V := V) Y hk hI (hC) m1 m2 hq KA S f
      simp only [f, ite_false]
      simp only [f] at G
      exact G.larger s1 le_rfl le_rfl le_rfl

/-- **The low rectangle: prices, sweeps, build**, for the programs of the contract; `LowOk'` asks `1 ≤ r.G.x`. -/
theorem low_ok' (kit : LowKit) (h : kit.Ok) : LowOk' (lowOf kit) := low_with solvers (fun b a => thm_calc b a) (fun b => lem_inputs b) kit h

end RangeLIS.Short.LowT
