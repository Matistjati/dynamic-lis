module

public import RangeLIS.CubeSpace.Final

/-!
# The parameters, the budgets and the random words are small

With the parameters of the final theorem: `T = side (n + 3)`, `M = T²`, `R = repetitions (n + 3) q`, for an array of `n` cells and values up to `B`.
`S` is `n + B + 3`.

* `params_small`: `T ≤ M ≤ 25 (n + 3)`, `R ≤ 32 q (n + 3)`, and the numbers that the program computes from them.
* `words_small`: a random word has at most `log₂ (n + 3) + 17` bits, and every rank that is read from it is at most `2^17 (n + 3)`.
* **`budgets_small`**: the two budgets are about `2^300 (R + 1)² lg^44` and `2^302 (R + 1) lg^44 (n / M + 2)`. The numbers `2^300` and `2^302` are
  constants, so a budget is below `2^600 q² S³`: polynomial, with a very large constant. **`budgets_bits`**: it has at most
  `605 + 2 log₂ q + 3 log₂ S` bits, thus `O(log (n + B))`. **`budgets_large`**: it has at least 301, so no budget fits in one word of 64 bits.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open DirectLIS
open O8 (side_five side_sq width_le)

/-! ### Logarithms -/

theorem le_scaled (l : ℕ) : l ≤ 64 * 2 ^ (l / 64) := by
  have h := Nat.lt_two_pow_self (n := l / 64)
  have := Nat.div_add_mod l 64
  omega

/-- `44` powers of a logarithm are below a constant times the number. -/
theorem pow_log (l : ℕ) : l ^ 44 ≤ 2 ^ 264 * 2 ^ l := by
  calc l ^ 44 ≤ (64 * 2 ^ (l / 64)) ^ 44 := Nat.pow_le_pow_left (le_scaled l) 44
    _ = 2 ^ 264 * 2 ^ (l / 64 * 44) := by rw [mul_pow, ← pow_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
    _ ≤ 2 ^ 264 * 2 ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lg_pow (m : ℕ) : lg m ^ 44 ≤ 2 ^ 265 * (m + 2) := by
  have h : 2 ^ Nat.log 2 (m + 2) ≤ m + 2 := Nat.pow_log_le_self 2 (by omega)
  calc lg m ^ 44 ≤ 2 ^ 264 * 2 ^ lg m := pow_log _
    _ = 2 ^ 265 * 2 ^ Nat.log 2 (m + 2) := by
        rw [show lg m = Nat.log 2 (m + 2) + 1 from rfl, pow_succ 2 (Nat.log 2 (m + 2)), show (2 : ℕ) ^ 265 = 2 ^ 264 * 2 from pow_succ 2 264]
        generalize 2 ^ 264 = x
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem log_le (m : ℕ) (h : 1 ≤ m) : Nat.log 2 m + 1 ≤ m := Nat.log_lt_self 2 (by omega)

/-! ### Parameters -/

variable {n q : ℕ}

theorem params_small (n q : ℕ) :
    let T := side (n + 3)
    let M := T ^ 2
    let R := repetitions (n + 3) q
    5 ≤ T ∧ T ≤ M ∧ M ≤ 25 * (n + 3) ∧ R ≤ 32 * q * (n + 3) ∧ 2 ^ Slow.height M ≤ 50 * (n + 3) ∧ Slow.share T M ≤ 100 * (n + 3) ∧
      O6.fuelOf T M R 1 ≤ 2 ^ 17 * (q + 1) * (n + 3) ^ 3 := by
  intro T M R
  have h1 : 5 ≤ T := side_five _
  have h2 : T ≤ M := Nat.le_self_pow (by norm_num) T
  have h3 : M ≤ 25 * (n + 3) := side_sq (by omega)
  have h0 : 1 ≤ n + 3 := by omega
  have h4 : R ≤ 32 * q * (n + 3) := by
    calc R = 32 * q * (Nat.log 2 (n + 3) + 1) := by unfold R repetitions; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (log_le _ h0)
  have h5 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · unfold Slow.height; rw [pow_succ]; omega
  · have a := Nat.div_le_self M T
    have b := Nat.div_le_self M (T / 4)
    unfold Slow.share; omega
  · have a : 1 * (2 * M * (Nat.log 2 M + 1)) / T ≤ 2 * M * M := by
      rw [one_mul]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (log_le M (by omega)))
    have b : 2 * M * M ≤ 1250 * (n + 3) ^ 2 := by nlinarith
    have c : 3 ≤ (n + 3) ^ 3 := by nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
    calc O6.fuelOf T M R 1 ≤ 32 * q * (n + 3) * (1250 * (n + 3) ^ 2) + 3 := Nat.add_le_add_right (Nat.mul_le_mul h4 (a.trans b)) 3
      _ ≤ 40000 * q * (n + 3) ^ 3 + (n + 3) ^ 3 := by
        have : 32 * q * (n + 3) * (1250 * (n + 3) ^ 2) = 40000 * q * (n + 3) ^ 3 := by ring
        omega
      _ ≤ _ := by nlinarith [Nat.zero_le (q * (n + 3) ^ 3), Nat.zero_le ((n + 3) ^ 3)]

/-! ### The random words -/

theorem words_small {R : ℕ} (words : Fin R → Fin (2 ^ Shared.width (side (n + 3)) (side (n + 3) ^ 2))) :
    Shared.width (side (n + 3)) (side (n + 3) ^ 2) ≤ Nat.log 2 (n + 3) + 17 ∧ (∀ r, (words r : ℕ) < 2 ^ 17 * (n + 3)) ∧
      ∀ k r, DynLIS.Headline.ranks (side (n + 3)) (side (n + 3) ^ 2) words k r ≤ 2 ^ 17 * (n + 3) := by
  have h := width_le (n := n + 3) (by omega)
  have p : 2 ^ Shared.width (side (n + 3)) (side (n + 3) ^ 2) ≤ 2 ^ 17 * (n + 3) := by
    refine (Nat.pow_le_pow_right (by norm_num) h).trans ?_
    rw [pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  refine ⟨h, fun r => (words r).isLt.trans_le p, fun k r => ?_⟩
  exact (Nat.succ_le_of_lt ((Nat.mod_le _ _).trans_lt (words r).isLt)).trans p

/-! ### The budgets -/

/-- The budget of a round of a block. -/
def roundBudget (n B q : ℕ) : ℕ := 2 ^ 300 * (repetitions (n + 3) q + 1) ^ 2 * lg (n + side (n + 3) ^ 2 + B + 3) ^ 44

/-- The budget of a job for the next structure. -/
def jobBudget (n B q : ℕ) : ℕ := (2 ^ 302 * (repetitions (n + 3) q + 1) * lg (n + side (n + 3) ^ 2 + B + 3) ^ 44 + 4) * (n / side (n + 3) ^ 2 + 2)

theorem budgets_small (n B : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    roundBudget n B q ≤ 2 ^ 600 * q ^ 2 * (n + B + 3) ^ 3 ∧ jobBudget n B q ≤ 2 ^ 600 * q ^ 2 * (n + B + 3) ^ 3 := by
  obtain ⟨_, _, h3, h4, _⟩ := params_small n q
  have hl : lg (n + side (n + 3) ^ 2 + B + 3) ^ 44 ≤ 2 ^ 270 * (n + B + 3) := by
    refine (lg_pow _).trans ?_
    have : n + side (n + 3) ^ 2 + B + 3 + 2 ≤ 2 ^ 5 * (n + B + 3) := by omega
    calc _ ≤ 2 ^ 265 * (2 ^ 5 * (n + B + 3)) := Nat.mul_le_mul_left _ this
      _ = _ := by rw [← mul_assoc, ← pow_add]
  have hR : repetitions (n + 3) q + 1 ≤ 2 ^ 6 * (q * (n + B + 3)) := by
    have a : 32 * q * (n + 3) ≤ 32 * (q * (n + B + 3)) := by rw [mul_assoc]; gcongr; omega
    have b : 1 ≤ q * (n + B + 3) := Nat.mul_pos hq (by omega)
    omega
  have hd : n / side (n + 3) ^ 2 + 2 ≤ n + B + 3 := by have := Nat.div_le_self n (side (n + 3) ^ 2); omega
  unfold roundBudget jobBudget
  generalize lg (n + side (n + 3) ^ 2 + B + 3) ^ 44 = l at *
  generalize repetitions (n + 3) q + 1 = r at *
  generalize n / side (n + 3) ^ 2 + 2 = d at *
  have hS : 1 ≤ n + B + 3 := by omega
  generalize n + B + 3 = S at *
  have mono : ∀ {i : ℕ}, i ≤ 600 → 2 ^ i * (q ^ 2 * S ^ 3) ≤ 2 ^ 600 * q ^ 2 * S ^ 3 := fun h => by
    rw [mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
  constructor
  · calc 2 ^ 300 * r ^ 2 * l ≤ 2 ^ 300 * (2 ^ 6 * (q * S)) ^ 2 * (2 ^ 270 * S) := by gcongr
      _ = 2 ^ 582 * (q ^ 2 * S ^ 3) := by
        rw [show (582 : ℕ) = 300 + 12 + 270 by norm_num, pow_add, pow_add, show 2 ^ 12 = (2 ^ 6) ^ 2 by rw [← pow_mul]]
        generalize 2 ^ 300 = x; generalize 2 ^ 270 = y; generalize 2 ^ 6 = z; ring
      _ ≤ _ := mono (by norm_num)
  · have one : 4 ≤ 2 ^ 578 * (q * S * S) := by
      have : 1 ≤ q * S * S := Nat.mul_pos (Nat.mul_pos hq hS) hS
      calc 4 = 2 ^ 2 * 1 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) this
    have main : 2 ^ 302 * r * l ≤ 2 ^ 578 * (q * S * S) := by
      calc 2 ^ 302 * r * l ≤ 2 ^ 302 * (2 ^ 6 * (q * S)) * (2 ^ 270 * S) := by gcongr
        _ = _ := by
          rw [show (578 : ℕ) = 302 + 6 + 270 by norm_num, pow_add, pow_add]
          generalize 2 ^ 302 = x; generalize 2 ^ 270 = y; generalize 2 ^ 6 = z; ring
    calc (2 ^ 302 * r * l + 4) * d ≤ (2 ^ 578 * (q * S * S) + 2 ^ 578 * (q * S * S)) * S := Nat.mul_le_mul (Nat.add_le_add main one) hd
      _ = 2 ^ 579 * (q * S ^ 3) := by
        rw [show (2 : ℕ) ^ 579 = 2 ^ 578 * 2 from pow_succ 2 578]; generalize 2 ^ 578 = x; ring
      _ ≤ 2 ^ 579 * (q ^ 2 * S ^ 3) := by gcongr; exact Nat.le_self_pow (by norm_num) q
      _ ≤ _ := mono (by norm_num)

/-- **The number of bits of a budget.** -/
theorem budgets_bits (n B : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    let bits := 605 + 2 * Nat.log 2 q + 3 * Nat.log 2 (n + B + 3)
    roundBudget n B q < 2 ^ bits ∧ jobBudget n B q < 2 ^ bits := by
  intro bits
  have h1 : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : n + B + 3 < 2 ^ (Nat.log 2 (n + B + 3) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have e : 2 ^ 600 * (2 ^ (Nat.log 2 q + 1)) ^ 2 * (2 ^ (Nat.log 2 (n + B + 3) + 1)) ^ 3 = 2 ^ bits := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have lt : 2 ^ 600 * q ^ 2 * (n + B + 3) ^ 3 < 2 ^ bits := by
    rw [← e]
    gcongr
  obtain ⟨a, b⟩ := budgets_small n B hq
  exact ⟨a.trans_lt lt, b.trans_lt lt⟩

/-- And a budget is never below `2^300`. -/
theorem budgets_large (n B q : ℕ) : 2 ^ 300 ≤ roundBudget n B q ∧ 2 ^ 300 ≤ jobBudget n B q := by
  have pos : 1 ≤ lg (n + side (n + 3) ^ 2 + B + 3) ^ 44 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold roundBudget jobBudget
  generalize lg (n + side (n + 3) ^ 2 + B + 3) ^ 44 = l at *
  constructor
  · rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) pos)
  · have : 2 ^ 300 ≤ 2 ^ 302 * (repetitions (n + 3) q + 1) * l := by
      rw [mul_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) pos))
    exact (this.trans (Nat.le_add_right _ 4)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end DynLIS.CubeOuter.Words
