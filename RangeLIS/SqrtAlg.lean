module

public import RangeLIS.SqrtAlgPhase

/-!
# The √N structure with every step counted: correctness and cost

A part of a larger file of the development: only what the theorems and tests of this project use, `rootS_val`,
`rootS_cost`.
-/

@[expose] public section

namespace RangeLIS

namespace SqrtAlg

open Steps

/-! ### The square root -/

theorem rootS_val (n : ℕ) : (rootS n).val = Nat.sqrt n := by
  obtain ⟨-, h2, h3, h4⟩ := bsearch_spec (fun s => decide (n < (s + 1) * (s + 1))) (Nat.zero_le (n + 1))
    (fun x y _ hxy _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact lt_of_lt_of_le hx (Nat.mul_le_mul (by omega) (by omega)))
  change (bsearch _ 0 (n + 1)).1 = _
  set r := (bsearch (fun s => decide (n < (s + 1) * (s + 1))) 0 (n + 1)).1 with hr
  have hs1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hs2 := Nat.sqrt_le n
  have hs3 := Nat.sqrt_le_self n
  rcases Nat.lt_trichotomy r (Nat.sqrt n) with h | h | h
  · have := h3 (by omega)
    simp only [decide_eq_true_eq] at this
    have h5 : (r + 1) * (r + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h h
    omega
  · exact h
  · have := h4 _ (Nat.zero_le _) h
    simp only [decide_eq_false_iff_not] at this
    exact absurd hs1 this

theorem rootS_cost (n : ℕ) : (rootS n).cost ≤ Nat.log 2 (n + 1) + 2 := by
  have := bsearch_probes (fun s => decide (n < (s + 1) * (s + 1))) 0 (n + 1)
  rw [Nat.sub_zero] at this
  simp only [rootS, cost_bind, cost_tick, cost_ofPair]
  omega

end SqrtAlg

open Steps SqrtAlg

end RangeLIS
