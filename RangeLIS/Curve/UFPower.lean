import RangeLIS.Curve.WNPart
import RangeLIS.Curve.ANum
import RangeLIS.Curve.BLog

/-!
# One power `(2 bits n)^a K^a` for all prices

**Paper:** `lem:regions`.

`Mild f`: `f n K` is below one power of `2 bits n` and `K`.  Constants, `K`, sums, products and powers are mild, and so is every `Price`, also at a size that is polynomial in `n` and `K`: the logs with the room `2 n^B + 2`, and the size `n + K (n + 1) H` of R5 with `H ≤ n^B` events.  `mild_calls`: the prices of the three loops.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (Price lg)

theorem two_le_bits (n : ℕ) : 2 ≤ 2 * bits n := by have := Logs.seven_le_bits n; omega
theorem two_bits (n : ℕ) : 0 < 2 * bits n := by have := two_le_bits n; omega

/-! ### One power for all prices -/

/-- A bound below one power of `2 bits n` and `K`. -/
def Mild (f : ℕ → ℕ → ℕ) : Prop := ∃ a, ∀ n K, 1 ≤ K → f n K ≤ (2 * bits n) ^ a * K ^ a

namespace Mild

variable {f g : ℕ → ℕ → ℕ}

theorem raise {n K a b : ℕ} (hK : 1 ≤ K) (h : a ≤ b) : (2 * bits n) ^ a * K ^ a ≤ (2 * bits n) ^ b * K ^ b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (two_bits n) h) (Nat.pow_le_pow_right hK h)

theorem mono (hg : Mild g) (h : ∀ n K, 1 ≤ K → f n K ≤ g n K) : Mild f := let ⟨a, ha⟩ := hg; ⟨a, fun n K hK => (h n K hK).trans (ha n K hK)⟩

theorem const (c : ℕ) : Mild fun _ _ => c := ⟨c, fun n K hK => by
  have h1 : c ≤ (2 * bits n) ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (two_le_bits n) c)
  exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hK))⟩

theorem self : Mild fun _ K => K := ⟨1, fun n K _ => by rw [pow_one, pow_one]; exact Nat.le_mul_of_pos_left _ (two_bits n)⟩

theorem mul (hf : Mild f) (hg : Mild g) : Mild fun n K => f n K * g n K := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun n K hK => (Nat.mul_le_mul (ha n K hK) (hb n K hK)).trans (le_of_eq (by rw [pow_add, pow_add]; ring))⟩

theorem add (hf : Mild f) (hg : Mild g) : Mild fun n K => f n K + g n K := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ((const 2).mul (g := fun n K => (2 * bits n) ^ max a b * K ^ max a b) ⟨max a b, fun _ _ _ => le_rfl⟩).mono fun n K hK => ?_
  have h1 := (ha n K hK).trans (raise hK (le_max_left a b))
  have h2 := (hb n K hK).trans (raise hK (le_max_right a b))
  show _ ≤ 2 * _
  omega

theorem pow (hf : Mild f) : ∀ k : ℕ, Mild fun n K => f n K ^ k
  | 0 => (const 1).mono fun _ _ _ => (pow_zero _).le
  | k + 1 => ((pow hf k).mul hf).mono fun _ _ _ => (pow_succ _ _).le

/-- The logarithm of a size that is polynomial in `n` and `K`. -/
theorem log {m : ℕ → ℕ → ℕ} (a b c d : ℕ) (h : ∀ n K, 1 ≤ K → m n K ≤ (a * n ^ b + c) * K ^ d) : Mild fun n K => lg (m n K) := by
  refine (((const (lg (a + c) + b + 1)).mul (g := fun n _ => lg n) ⟨1, fun n K hK => ?_⟩).add ((const (d + 1)).mul self)).mono fun n K hK => ?_
  · rw [pow_one, pow_one]; exact (Logs.lg_le n).trans (Nat.le_mul_of_pos_right _ hK)
  · have h1 : lg (m n K) ≤ lg (a * n ^ b + c) + Nat.log 2 (K ^ d) + 1 := by
      unfold lg
      have hp : 0 < K ^ d := Nat.pow_pos hK
      have h2 : m n K + 2 ≤ (a * n ^ b + c + 2) * K ^ d := by
        have := h n K hK
        have h3 : 2 ≤ 2 * K ^ d := by omega
        calc _ ≤ (a * n ^ b + c) * K ^ d + 2 * K ^ d := Nat.add_le_add this h3
          _ = _ := by ring
      have h4 : m n K + 2 < 2 ^ ((Nat.log 2 (a * n ^ b + c + 2) + 1) + (Nat.log 2 (K ^ d) + 1)) := by
        rw [pow_add]
        exact h2.trans_lt (Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.lt_pow_succ_log_self (by norm_num) _))
      have := Nat.log_lt_of_lt_pow (by omega) h4
      omega
    have h5 : lg (a * n ^ b + c) ≤ (lg (a + c) + b + 1) * lg n := DynLIS.CubeBlock.K3.lg_poly_le le_rfl
    have h6 : Nat.log 2 (K ^ d) ≤ d * K := by
      have : K ^ d ≤ 2 ^ (d * K) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le d
      exact (Nat.log_mono_right this).trans (Nat.log_pow (by norm_num) _).le
    show _ ≤ _ + (d + 1) * K
    have : (d + 1) * K = d * K + K := by ring
    omega

/-- **A price** at such a size. -/
theorem unit (P : Price) {m κ : ℕ → ℕ → ℕ} (hm : Mild fun n K => lg (m n K)) (hκ : Mild κ) : Mild fun n K => P.unit (m n K) (κ n K) :=
  ((const P.c).mul (hm.pow P.e)).mul (hκ.add (const 1))

end Mild

/-- **The prices of `start`, `move`, `set`** in the form in which cm has them: `P` at the size `n` and at the size of R5 with at most `n ^ B` events, the logs with the room `2 n^B + 2`, all with reads of the price `4 K`. -/
theorem mild_calls (P P' Q : Price) (B c : ℕ) : Mild fun n K => c * (K + 1) * (P.unit n (4 * K) + P'.unit (n + K * ((n + 1) * n ^ B)) (4 * K) + Q.unit (2 * n ^ B + 2) 0 + 1) := by
  have h4 : Mild fun _ K => 4 * K := (Mild.const 4).mul .self
  have s1 : Mild fun n _ => lg n := .log 1 1 0 0 fun n K _ => by simp
  have s2 : Mild fun n K => lg (n + K * ((n + 1) * n ^ B)) := .log 3 (B + 1) 3 1 fun n K hK => by
    have h1 : n ^ B ≤ n ^ (B + 1) + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases B with _ | B <;> simp
      · exact (Nat.pow_le_pow_right hn (by omega)).trans (Nat.le_succ _)
    have h2 : n ≤ n ^ (B + 1) := Nat.le_self_pow (by omega) n
    have h3 : (n + 1) * n ^ B = n ^ (B + 1) + n ^ B := by ring
    rw [h3, pow_one]
    nlinarith [Nat.mul_le_mul_left K h1, Nat.mul_le_mul hK h2]
  have s3 : Mild fun n _ => lg (2 * n ^ B + 2) := .log 2 B 2 0 fun n K _ => by simp
  exact ((Mild.const c).mul (.add .self (.const 1))).mul ((((Mild.unit P s1 h4).add (.unit P' s2 h4)).add (.unit Q s3 (.const 0))).add (.const 1))

end RangeLIS.Curve.Ind.Comp
