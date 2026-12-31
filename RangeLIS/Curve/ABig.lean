import RangeLIS.Curve.APlay
import RangeLIS.Curve.AHist

/-!
# The numbers of the logs (D1)

**Paper:** `sec:numbers`, `def:contract`.

"`Λ` bounds everything that is a power of the logarithm": one exponent `b` for all prices of the logs.  `nums`: with `Big B b` there is a `Λ` with `Rate`, the reading of the clock is `≤ Λ`, and `512 Λ³ K² ≤ K'`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (lg Price)

variable {B : ℕ}

theorem lg_lt {n k : ℕ} (h : n + 2 < 2 ^ k) : lg n ≤ k := by
  unfold lg
  exact Nat.log_lt_of_lt_pow (by omega) h

theorem unit_fit (P : Price) (n : ℕ) {m : ℕ} (h : lg m ≤ Lg n) : P.unit m 0 ≤ Lg n ^ (P.c + P.e) := by
  unfold Price.unit
  have h1 : P.c ≤ Lg n ^ P.c := (Nat.lt_pow_self (by norm_num : 1 < 8)).le.trans (const_le n _)
  calc P.c * lg m ^ P.e * (0 + 1) = P.c * lg m ^ P.e := by ring
    _ ≤ Lg n ^ P.c * Lg n ^ P.e := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h _)
    _ = _ := (pow_add _ _ _).symm

/-- The exponent of `Λ`. -/
def expo (B : ℕ) : ℕ := (triangleGood.1.c + triangleGood.1.e) + (changeGood.1.c + changeGood.1.e) + (B + 2)

structure Nums (W : Truth) (I : Place) (N : Num) (now Λ K K' : ℕ) : Prop where
  rate : Rate (12 * W.n) ⟨N, W.seed, bits W.n, I⟩ Λ
  clock : lg (I.loc W now) + 1 ≤ Λ
  one : 1 ≤ K
  up : 512 * (Λ ^ 3 * K ^ 2) ≤ K'
  bins : 512 * bits W.n ^ 6 ≤ K' ∧ 512 * bits W.n ^ 6 ≤ N.S

/-- **One exponent for everything.** -/
theorem nums (B : ℕ) : ∃ b, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (W : Truth) (I : Place) (now : ℕ), Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → I.Ok W → I.D₀ ≤ now → now ≤ W.es.length → ∃ Λ, Nums W I st.N now Λ K K' := by
  refine ⟨3 * expo B + 11, fun p st κ₀ K K' W I now hB hW hn hI h0 hnow => ?_⟩
  obtain ⟨f1, f2, f3⟩ := Big.fit hB
  rw [← hn] at f1 f2 f3
  have h8 := eight_le W.n
  have hb7 := seven_le_bits W.n
  have h64 := lt_two_pow W.n
  have mono : ∀ {i j : ℕ}, i ≤ j → Lg W.n ^ i ≤ Lg W.n ^ j := fun h => Nat.pow_le_pow_right (by omega) h
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans f2
  have l12 : lg (12 * W.n) ≤ bits W.n := lg_lt (by omega)
  have lL : lg (12 * W.n) ≤ Lg W.n := l12.trans (by unfold Lg; omega)
  have self : Lg W.n ≤ Lg W.n ^ expo B := Nat.le_self_pow (by unfold expo; omega) _
  have h512 : 512 ≤ Lg W.n ^ 3 := const_le W.n 3
  have hS : 512 * bits W.n ^ 6 ≤ Lg W.n ^ 8 := by
    have a := bins_le W.n
    calc 512 * bits W.n ^ 6 = 2 * (256 * bits W.n ^ 6) := by ring
      _ ≤ 8 * Lg W.n ^ 7 := Nat.mul_le_mul (by norm_num) a
      _ ≤ Lg W.n * Lg W.n ^ 7 := Nat.mul_le_mul_right _ h8
      _ = Lg W.n ^ 8 := by ring
  have hS' : Lg W.n ^ (3 * expo B + 11) ≤ st.N.S := by
    have w := hB.place.num.wide.1
    have g := hB.place.num.one.2.1
    rw [← hn] at w
    exact (Nat.le_mul_of_pos_right _ g).trans w
  refine ⟨Lg W.n ^ expo B, ⟨h8.trans self, lL.trans self, ?_, ?_, ?_, ?_⟩, ?_, hK, ?_, hS.trans ((mono (by omega)).trans f1), hS.trans ((mono (by omega)).trans hS')⟩
  · show bits W.n ≤ _
    exact le_trans (by unfold Lg; omega) self
  · show Nat.clog 2 (I.e - I.d + 1).toNat + 1 ≤ _
    have l := hI.labels
    have : Nat.clog 2 (I.e - I.d + 1).toNat ≤ bits W.n := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    exact le_trans (by unfold Lg; omega) self
  · exact (unit_fit _ _ lL).trans (mono (by unfold expo; omega))
  · exact (unit_fit _ _ lL).trans (mono (by unfold expo; omega))
  · have a : I.loc W now ≤ W.n ^ B := by
      refine le_trans ?_ hW.short
      unfold Place.loc Place.own
      refine (List.length_filter_le _ _).trans ?_
      unfold RangeLIS.PaperText.Below.evsAt
      split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
    have b : W.n ^ B ≤ 2 ^ (bits W.n * B) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    have c : lg (I.loc W now) ≤ bits W.n * B + 2 := lg_lt (by
      have := Nat.one_le_pow (bits W.n * B) 2 (by norm_num)
      rw [pow_add]; omega)
    have d : B + 1 ≤ Lg W.n ^ (B + 1) := (Nat.lt_pow_self (by norm_num : 1 < 8)).le.trans (const_le W.n _)
    have e : bits W.n * B + 3 ≤ Lg W.n * (B + 1) := by unfold Lg; nlinarith
    calc _ ≤ Lg W.n * (B + 1) := by omega
      _ ≤ Lg W.n * Lg W.n ^ (B + 1) := Nat.mul_le_mul_left _ d
      _ = Lg W.n ^ (B + 2) := by ring
      _ ≤ _ := mono (by unfold expo; omega)
  · refine le_trans ?_ f3
    have a : 512 * ((Lg W.n ^ expo B) ^ 3 * K ^ 2) = (512 * Lg W.n ^ (3 * expo B)) * K ^ 2 := by rw [← pow_mul, Nat.mul_comm (expo B) 3]; ring
    rw [a]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hK (by omega))
    calc _ ≤ Lg W.n ^ 3 * Lg W.n ^ (3 * expo B) := Nat.mul_le_mul_right _ h512
      _ = Lg W.n ^ (3 + 3 * expo B) := (pow_add _ _ _).symm
      _ ≤ _ := mono (by omega)

end RangeLIS.Curve.Ind.Logs
