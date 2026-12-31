import RangeLIS.Curve.SRawDefs

/-!
# Bisection, and reading a part of an array

**Paper:** `thm:two-dates`.

"Find the sublist … by two bisections per axis."  `bisT_spec`: the first place of a condition that stays true, on `[lo, hi)` with `hi - lo < 2 ^ m`, in at most `m + 1` rounds.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

theorem bisT_spec {p : ℕ → Steps Bool} {c : ℕ} : ∀ (e m lo hi : ℕ), hi - lo < e → hi - lo < 2 ^ m → lo ≤ hi → (∀ i j, lo ≤ i → i ≤ j → j < hi → (p i).val = true → (p j).val = true) → (∀ i, lo ≤ i → i < hi → (p i).cost ≤ c) →
    (lo ≤ (bisT p e lo hi).val ∧ (bisT p e lo hi).val ≤ hi) ∧ (∀ i, lo ≤ i → i < hi → ((p i).val = true ↔ (bisT p e lo hi).val ≤ i)) ∧ (bisT p e lo hi).cost ≤ (m + 1) * (c + 1)
  | 0, m, lo, hi, he, _, _, _, _ => absurd he (Nat.not_lt_zero _)
  | e + 1, m, lo, hi, he, hm, hl, mono, hc => by
    by_cases h : hi ≤ lo
    · simp only [bisT, if_pos h, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      exact ⟨⟨le_rfl, hl⟩, fun i h1 h2 => by omega, by nlinarith [Nat.zero_le m, Nat.zero_le c, Nat.zero_le (m * c)]⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hm; omega)
      rw [pow_succ] at hm
      have c0 := hc ((lo + hi) / 2) (by omega) (by omega)
      have e0 : (m + 1 + 1) * (c + 1) = (m + 1) * (c + 1) + (c + 1) := by ring
      by_cases t : (p ((lo + hi) / 2)).val = true
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := bisT_spec e m lo ((lo + hi) / 2) (by omega) (by omega) (by omega) (fun i j h1 h2 h3 => mono i j h1 h2 (by omega)) fun i h1 h2 => hc i h1 (by omega)
        simp only [bisT, if_neg h, val_bind, cost_bind, cost_tick, t, if_true]
        refine ⟨⟨a1, by omega⟩, fun i h1 h2 => ?_, by omega⟩
        by_cases hi' : i < (lo + hi) / 2
        · exact a3 i h1 hi'
        · exact ⟨fun _ => by omega, fun _ => mono _ i (by omega) (by omega) h2 t⟩
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := bisT_spec e m ((lo + hi) / 2 + 1) hi (by omega) (by omega) (by omega) (fun i j h1 h2 h3 => mono i j (by omega) h2 h3) fun i h1 h2 => hc i (by omega) h2
        simp only [bisT, if_neg h, val_bind, cost_bind, cost_tick, if_neg t]
        refine ⟨⟨by omega, a2⟩, fun i h1 h2 => ?_, by omega⟩
        by_cases hi' : (lo + hi) / 2 < i
        · exact a3 i hi' h2
        · exact ⟨fun g => absurd (mono i _ h1 (by omega) (by omega) g) t, fun g => by omega⟩

/-- On a whole array of `n` places. -/
theorem bis_all {p : ℕ → Steps Bool} {c n : ℕ} (mono : ∀ i j, i ≤ j → j < n → (p i).val = true → (p j).val = true) (hc : ∀ i, i < n → (p i).cost ≤ c) :
    (bisT p (n + 1) 0 n).val ≤ n ∧ (∀ i, i < n → ((p i).val = true ↔ (bisT p (n + 1) 0 n).val ≤ i)) ∧ (bisT p (n + 1) 0 n).cost ≤ (Nat.log 2 (n + 1) + 2) * (c + 1) := by
  have h : n - 0 < 2 ^ (Nat.log 2 (n + 1) + 1) := by have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 1); rw [Nat.succ_eq_add_one] at this; omega
  obtain ⟨⟨_, a⟩, b, d⟩ := bisT_spec (p := p) (c := c) (n + 1) _ 0 n (by omega) h (Nat.zero_le _) (fun i j _ => mono i j) fun i _ => hc i
  exact ⟨a, fun i hi => b i (Nat.zero_le _) hi, d⟩

variable {α : Type}

/-- The first member with `p`, in a list on which `p` stays true. -/
theorem firstA_spec {L : List α} {p : α → Bool} (mono : L.Pairwise fun a b => p a = true → p b = true) :
    (firstA L.toArray p).val ≤ L.length ∧ (∀ (i : ℕ) (h : i < L.length), (p L[i] = true ↔ (firstA L.toArray p).val ≤ i)) ∧ (firstA L.toArray p).cost ≤ (Nat.log 2 (L.length + 1) + 2) * 2 := by
  have val : ∀ (i : ℕ) (h : i < L.length), (readT L.toArray p i).val = p L[i] := fun i h => by
    simp only [readT, val_bind, val_pure, List.getElem?_toArray, List.getElem?_eq_getElem h, Option.any_some]
  have := bis_all (p := readT L.toArray p) (c := 1) (n := L.length) (fun i j hij hj h => by
    rw [val i (by omega)] at h; rw [val j hj]
    rcases hij.eq_or_lt with rfl | hij
    · exact h
    · exact List.pairwise_iff_getElem.1 mono i j (by omega) hj hij h) fun i _ => by simp [readT]
  simp only [firstA, List.size_toArray]
  exact ⟨this.1, fun i h => by rw [← val i h]; exact this.2.1 i h, this.2.2⟩

/-- `segT` reads the places `i … i + m - 1`. -/
theorem segT_spec (L : List α) : ∀ (m i : ℕ) (_ : i + m ≤ L.length), (segT L.toArray i m).val = (List.range' i m).pmap (fun k (h : k < L.length) => (k, L[k])) (fun k hk => by have := List.mem_range'_1.1 hk; omega) ∧ (segT L.toArray i m).cost ≤ m + 1
  | 0, i, _ => by simp [segT]
  | m + 1, i, h => by
    obtain ⟨a, b⟩ := segT_spec L m (i + 1) (by omega)
    have g : L.toArray[i]? = some L[i] := by rw [List.getElem?_toArray, List.getElem?_eq_getElem (by omega)]
    simp only [segT, val_bind, cost_bind, cost_tick, g, val_pure, cost_pure, a]
    exact ⟨by simp [List.range'_succ], by omega⟩

end RangeLIS.Curve
