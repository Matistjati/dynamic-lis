module

public import RangeLIS.SqrtAlg

/-!
# Balanced blocks: `O(√n log^(5/2) n)` steps for an assignment

A part of a larger file of the development: only what the theorems and tests of this project use, `log2S_spec`.
-/

@[expose] public section

namespace RangeLIS

namespace SqrtAlg

open Steps DynLIS

variable {n b L cM : ℕ}

/-! ### Computing it -/

theorem log2S_spec : ∀ n : ℕ, (log2S n).val = Nat.log 2 n ∧ (log2S n).cost = Nat.log 2 n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [log2S]
    by_cases h : n ≤ 1
    · have : Nat.log 2 n = 0 := Nat.log_of_lt (by omega)
      simp [h, this]
    · obtain ⟨h1, h2⟩ := ih (n / 2) (by omega)
      have e : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      simp only [h, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, e]
      exact ⟨trivial, by omega⟩

end SqrtAlg

open Steps SqrtAlg

end RangeLIS
