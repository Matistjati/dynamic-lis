module

public import RangeLIS.TreeAlgDefs
public import RangeLIS.SqrtAlgTree

/-!
# A stored kernel from the cells, by the static oracle

A part of a larger file of the development: only what the theorems and tests of this project use, `searchS_aux`,
`searchS_spec`.
-/

@[expose] public section

namespace RangeLIS.TreeAlg

open Steps

/-! ### Binary search -/

theorem Store.searchS_aux (P : ℕ → Steps Bool) (c : ℕ) : ∀ (k lo hi : ℕ),
    (∀ i, lo ≤ i → i < hi → (P i).cost ≤ c) → hi - lo < 2 ^ k →
    (searchS P lo hi).val = (bsearch (fun i => (P i).val) lo hi).1 ∧ (searchS P lo hi).cost ≤ k * (c + 1) + 1 := by
  intro k
  induction k with
  | zero =>
    intro lo hi _ h
    rw [pow_zero] at h
    have hlt : ¬ lo < hi := by omega
    rw [searchS, bsearch]
    simp [hlt]
  | succ k ih =>
    intro lo hi hc h
    rw [pow_succ] at h
    rw [searchS, bsearch]
    by_cases hlt : lo < hi
    · have h1 := hc ((lo + hi) / 2) (by omega) (by omega)
      obtain ⟨a1, a2⟩ := ih lo ((lo + hi) / 2) (fun i hi1 hi2 => hc i hi1 (by omega)) (by omega)
      obtain ⟨b1, b2⟩ := ih ((lo + hi) / 2 + 1) hi (fun i hi1 hi2 => hc i (by omega) hi2) (by omega)
      simp only [hlt, ↓reduceDIte, val_bind, cost_bind, cost_tick, val_ite, cost_ite, Nat.add_mul, Nat.one_mul]
      cases (P ((lo + hi) / 2)).val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨b1, by omega⟩
      · simp only [↓reduceIte]
        exact ⟨a1, by omega⟩
    · simp [hlt]

theorem searchS_spec (P : ℕ → Steps Bool) (lo hi c N : ℕ) (hc : ∀ i, lo ≤ i → i < hi → (P i).cost ≤ c)
    (hN : hi - lo ≤ N) :
    (searchS P lo hi).val = (bsearch (fun i => (P i).val) lo hi).1 ∧
      (searchS P lo hi).cost ≤ (Nat.log 2 N + 1) * (c + 1) + 1 :=
  Store.searchS_aux P c (Nat.log 2 N + 1) lo hi hc
    (lt_of_le_of_lt hN (Nat.lt_pow_succ_log_self (by norm_num) N))

open Store

end RangeLIS.TreeAlg
