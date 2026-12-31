import RangeLIS.CubeBlock.StorePrice
import RangeLIS.PaperText.FDefs

/-!
# The constants of a step: `Mild`

**Paper:** `lem:dates`.

`Mild f`: `f n K ≤ (2 L)^b K^b` with `L = bits n`, for a fixed `b`: the form of (34a).  Sums, products, powers, logarithms of polynomial sizes and prices are mild; `mild` proves it for a given expression.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open DynLIS.CubeOuter (Price lg)
open RangeLIS.PaperText.Below (bits NN)

/-- At most one power of `2 L` times the same power of the constant. -/
def Mild (f : ℕ → ℕ → ℕ) : Prop := ∃ b, ∀ n K, 1 ≤ K → f n K ≤ (2 * bits n) ^ b * K ^ b

theorem lg_le_bits (n : ℕ) : lg n ≤ bits n := by
  have h : NN n ≤ 2 ^ bits n := Nat.le_pow_clog (by norm_num) _
  exact DynLIS.CubeBlock.K3.lg_le_of_lt (lt_of_lt_of_le (by unfold NN; omega) h)

theorem one_le_bits (n : ℕ) : 1 ≤ bits n := (DynLIS.CubeBlock.K3.one_le_lg n).trans (lg_le_bits n)

theorem pow_up {n K b b' : ℕ} (hK : 1 ≤ K) (h : b ≤ b') : (2 * bits n) ^ b * K ^ b ≤ (2 * bits n) ^ b' * K ^ b' := by
  have := one_le_bits n
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right hK h)

theorem one_le_up {n K b : ℕ} (hK : 1 ≤ K) : 1 ≤ (2 * bits n) ^ b * K ^ b := by
  have := one_le_bits n
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hK)

namespace Mild

variable {f g : ℕ → ℕ → ℕ}

theorem mono (hg : Mild g) (h : ∀ n K, 1 ≤ K → f n K ≤ g n K) : Mild f := let ⟨b, hb⟩ := hg; ⟨b, fun n K hK => (h n K hK).trans (hb n K hK)⟩

theorem const (c : ℕ) : Mild fun _ _ => c := ⟨c, fun n K hK => by
  have := one_le_bits n
  calc c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    _ ≤ (2 * bits n) ^ c := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos hK)⟩

theorem self : Mild fun _ K => K := ⟨1, fun n K hK => by
  have := one_le_bits n
  rw [pow_one, pow_one]; exact Nat.le_mul_of_pos_left _ (by omega)⟩

theorem log : Mild fun n _ => lg n := ⟨1, fun n K hK => by
  have := lg_le_bits n
  rw [pow_one, pow_one]; exact (this.trans (by omega : bits n ≤ 2 * bits n)).trans (Nat.le_mul_of_pos_right _ hK)⟩

theorem mul (hf : Mild f) (hg : Mild g) : Mild fun n K => f n K * g n K := by
  obtain ⟨b, hb⟩ := hf; obtain ⟨c, hc⟩ := hg
  exact ⟨b + c, fun n K hK => (Nat.mul_le_mul (hb n K hK) (hc n K hK)).trans (le_of_eq (by rw [pow_add, pow_add]; ring))⟩

theorem add (hf : Mild f) (hg : Mild g) : Mild fun n K => f n K + g n K := by
  obtain ⟨b, hb⟩ := hf; obtain ⟨c, hc⟩ := hg
  refine ⟨b + c + 1, fun n K hK => ?_⟩
  have h1 := (hb n K hK).trans (pow_up hK (Nat.le_add_right b c))
  have h2 := (hc n K hK).trans (pow_up hK (Nat.le_add_left c b))
  have := one_le_bits n
  beta_reduce
  calc _ ≤ 2 * ((2 * bits n) ^ (b + c) * K ^ (b + c)) := by omega
    _ ≤ (2 * bits n * K) * ((2 * bits n) ^ (b + c) * K ^ (b + c)) := Nat.mul_le_mul_right _ ((by omega : 2 ≤ 2 * bits n).trans (Nat.le_mul_of_pos_right _ hK))
    _ = _ := by rw [pow_succ, pow_succ]; ring

theorem pow (hf : Mild f) : ∀ k : ℕ, Mild fun n K => f n K ^ k
  | 0 => (const 1).mono fun _ _ _ => le_of_eq (pow_zero _)
  | k + 1 => ((pow hf k).mul hf).mono fun _ _ _ => le_of_eq (pow_succ _ _)

/-- A price, for a mild reading. -/
theorem unit (P : Price) (hf : Mild f) : Mild fun n K => P.unit n (f n K) :=
  (((const P.c).mul (log.pow P.e)).mul (hf.add (const 1))).mono fun _ _ _ => le_rfl

/-- A logarithm of a product is at most the sum of the logarithms. -/
theorem lg_mul (a b : ℕ) : lg (a * b) ≤ lg a + lg b := by
  apply DynLIS.CubeBlock.K3.lg_le_of_lt
  have h1 := DynLIS.CubeBlock.K3.lt_two_pow_lg a
  have h2 := DynLIS.CubeBlock.K3.lt_two_pow_lg b
  rw [pow_add]
  calc a * b + 2 < (a + 2) * (b + 2) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul h1.le h2.le

theorem lg_add (a b : ℕ) : lg (a + b) ≤ lg a + lg b := by
  apply DynLIS.CubeBlock.K3.lg_le_of_lt
  have h1 := DynLIS.CubeBlock.K3.lt_two_pow_lg a
  have h2 := DynLIS.CubeBlock.K3.lt_two_pow_lg b
  rw [pow_add]
  calc a + b + 2 < (a + 2) * (b + 2) := by nlinarith [Nat.zero_le (a * b)]
    _ ≤ _ := Nat.mul_le_mul h1.le h2.le

theorem lg_le_self (a : ℕ) : lg a ≤ a + 2 := DynLIS.CubeBlock.K3.lg_le_of_lt Nat.lt_two_pow_self

/-- A size with a mild logarithm. -/
theorem lg_of_mild (hf : Mild f) : Mild fun n K => lg (f n K) := (hf.add (const 2)).mono fun _ _ _ => lg_le_self _
theorem lg_prod (hf : Mild fun n K => lg (f n K)) (hg : Mild fun n K => lg (g n K)) : Mild fun n K => lg (f n K * g n K) := (hf.add hg).mono fun _ _ _ => lg_mul _ _
theorem lg_sum (hf : Mild fun n K => lg (f n K)) (hg : Mild fun n K => lg (g n K)) : Mild fun n K => lg (f n K + g n K) := (hf.add hg).mono fun _ _ _ => lg_add _ _
theorem lg_npow (a : ℕ) : Mild fun n _ => lg (n ^ a) := ((const (a + 1)).mul log).mono fun n _ _ => DynLIS.CubeBlock.K3.lg_pow_le n a

/-- A price at a size with a mild logarithm. -/
theorem unit_at (P : Price) {s : ℕ → ℕ → ℕ} (hs : Mild fun n K => lg (s n K)) (hf : Mild f) : Mild fun n K => P.unit (s n K) (f n K) :=
  (((const P.c).mul (hs.pow P.e)).mul (hf.add (const 1))).mono fun _ _ _ => le_rfl

end Mild

/-- Proves `Mild` for sums, products, powers, logarithms and prices. -/
macro "mild" : tactic => `(tactic| repeat with_reducible first
  | assumption | exact Mild.const _ | exact Mild.self | exact Mild.log | exact Mild.lg_npow _
  | refine Mild.add ?_ ?_ | refine Mild.mul ?_ ?_ | refine Mild.pow ?_ _ | refine Mild.unit _ ?_ | refine Mild.unit_at _ ?_ ?_
  | refine Mild.lg_sum ?_ ?_ | refine Mild.lg_prod ?_ ?_ | refine Mild.lg_of_mild ?_)

example (P Q : Price) (B : ℕ) : Mild fun n K => P.unit (4 * n + 1 + n ^ B * K * (K + 1)) (Q.unit n K + K ^ 2 * lg n) * (K + 1) ^ 2 + 5 := by mild

end RangeLIS.Curve.Ind
