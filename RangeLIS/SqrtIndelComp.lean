module

public import RangeLIS.SqrtIndelDefs

/-!
# Insertions and deletions, counted: computing the lengths

A part of a larger file of the development: only what the theorems and tests of this project use, `digitsS_spec`.
-/

@[expose] public section

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg

theorem digitsS_spec : ∀ n : ℕ, (digitsS n).val = Nat.size n ∧ (digitsS n).cost = Nat.size n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [digitsS]
    by_cases h : n = 0
    · subst h; simp
    · obtain ⟨h1, h2⟩ := ih (n / 2) (by omega)
      have e : Nat.size n = Nat.size (n / 2) + 1 := by
        conv_lhs => rw [← Nat.bit_bodd_div2 n]
        rw [Nat.size_bit (by rw [Nat.bit_bodd_div2]; exact h), Nat.div2_val]
      simp only [h, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, e]
      exact ⟨trivial, by omega⟩

end RangeLIS.SqrtIndel
