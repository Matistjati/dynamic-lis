import RangeLIS.Short.ClaimsUnits

/-!
# Short proof, composition 6: the capacities of the levels

**Paper:** `lem:units` (a): "a group at depth `j` has at most `S (g/2)^(h-j) + S` points".

| words of the text | here |
|---|---|
| the outermost group has at most `n ≤ S (g/2)^h + S` points | `cap_root` |
| a crossing or a starting unit with `m` points in a group with the capacity `h + 1`: its groups have at most `⌈m/g⌉ + u x` points, capacity `h` | `cap_step`: the hypothesis `InUnit h` of the contracts follows from the capacity of the group and `Quota` |
| "at the last level there are only leaf units and bottom units" | `cap_zero`: at most `2 S ≤ S²` points |
-/

set_option autoImplicit false

namespace RangeLIS.Short

variable {g h n S m H : ℕ}

theorem cap_mono {m' : ℕ} (h : Cap g S H m) (h' : m' ≤ m) : Cap g S H m' := (Nat.mul_le_mul_right _ h').trans h

theorem cap_root (z : Sizes g h n S) (hm : m ≤ n) : Cap g S h m := by
  unfold Cap
  have hS : 1 ≤ S := le_trans (Nat.mul_pos (Curve.Sample.bins_pos n) (pow_pos (by have := z.g16; omega) 2)) z.bins
  calc m * 2 ^ h ≤ g ^ h := (Nat.mul_le_mul_right _ hm).trans z.deep
    _ ≤ g ^ h + 2 ^ h := Nat.le_add_right _ _
    _ ≤ S * (g ^ h + 2 ^ h) := Nat.le_mul_of_pos_left _ hS

theorem cap_zero (z : Sizes g H n S) (hm : Cap g S 0 m) : m ≤ 2 * S ∧ m ≤ S ^ 2 := by
  have h1 : m ≤ 2 * S := by unfold Cap at hm; simpa [Nat.mul_comm] using hm
  have h2 : 2 ≤ S := by
    refine le_trans ?_ z.bins
    calc 2 ≤ 1 * 16 ^ 2 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (Curve.Sample.bins_pos n) (Nat.pow_le_pow_left z.g16 2)
  exact ⟨h1, h1.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ h2)⟩

theorem cap_step (z : Sizes g H n S) (hm : Cap g S (h + 1) m) : Cap g S h ((m + g - 1) / g + lifetime n S (sizeOf S m)) := by
  have g16 := z.g16
  have hM : 256 ≤ Curve.Sample.bins n := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Curve.Sample.bits_one n))
  have hS : 256 * g ^ 2 ≤ S := (Nat.mul_le_mul_right _ hM).trans z.bins
  have Spos : 0 < S := lt_of_lt_of_le (by positivity) hS
  obtain ⟨u, hu⟩ : ∃ u, u = S / Curve.Sample.bins n := ⟨_, rfl⟩
  have u1 : 256 * u ≤ S := by
    rw [hu]; exact (Nat.mul_le_mul_right _ hM).trans (Nat.mul_div_le _ _)
  -- `x S² ≤ m + S²`
  have x1 : sizeOf S m * S ^ 2 ≤ m + S ^ 2 := by
    unfold sizeOf
    rcases le_total 1 ((m + S ^ 2 - 1) / S ^ 2) with h | h
    · rw [max_eq_right h]; exact (Nat.div_mul_le_self _ _).trans (by omega)
    · rw [max_eq_left h]; omega
  have c1 : (m + g - 1) / g * g ≤ m + g := (Nat.div_mul_le_self _ _).trans (by omega)
  unfold lifetime Cap at *
  rw [← hu]
  obtain ⟨c, hc⟩ : ∃ c, c = (m + g - 1) / g := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = sizeOf S m := ⟨_, rfl⟩
  rw [← hc] at c1 ⊢
  rw [← hx] at x1 ⊢
  have gS : 256 * g ≤ S := (Nat.mul_le_mul_left _ (by nlinarith)).trans hS
  -- `u x ≤ m / (2^16 g) + S / 256`
  have x2 : 65536 * (g * (u * x)) ≤ m + 256 * (g * S) := by
    have h1 : 256 * (u * x) * S ≤ m + S ^ 2 := by
      calc 256 * (u * x) * S = (256 * u) * (x * S) := by ring
        _ ≤ S * (x * S) := Nat.mul_le_mul_right _ u1
        _ = x * S ^ 2 := by ring
        _ ≤ _ := x1
    refine Nat.le_of_mul_le_mul_left (?_ : S * _ ≤ S * _) Spos
    calc S * (65536 * (g * (u * x))) = 256 * g * (256 * (u * x) * S) := by ring
      _ ≤ 256 * g * (m + S ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 256 * g * m + 256 * g * S ^ 2 := by ring
      _ ≤ S * m + 256 * g * S ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ gS) _
      _ = _ := by ring
  refine Nat.le_of_mul_le_mul_left (?_ : g * _ ≤ g * _) (by omega : 0 < g)
  have a1 : 2 * (m * 2 ^ h) ≤ g * (S * g ^ h) + 2 * (S * 2 ^ h) := by
    calc 2 * (m * 2 ^ h) = m * 2 ^ (h + 1) := by ring
      _ ≤ _ := hm
      _ = _ := by ring
  have a2 : c * g * 2 ^ h ≤ m * 2 ^ h + g * 2 ^ h := by rw [← add_mul]; exact Nat.mul_le_mul_right _ c1
  have a3 : 256 * (g * 2 ^ h) ≤ S * 2 ^ h := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ gS
  have a4 : 65536 * (g * (u * x) * 2 ^ h) ≤ m * 2 ^ h + 256 * (g * (S * 2 ^ h)) := by
    calc _ = 65536 * (g * (u * x)) * 2 ^ h := by ring
      _ ≤ (m + 256 * (g * S)) * 2 ^ h := Nat.mul_le_mul_right _ x2
      _ = _ := by ring
  have a5 : 16 * (S * 2 ^ h) ≤ g * (S * 2 ^ h) := Nat.mul_le_mul_right _ g16
  have e1 : g * ((c + u * x) * 2 ^ h) = c * g * 2 ^ h + g * (u * x) * 2 ^ h := by ring
  have e2 : g * (S * (g ^ h + 2 ^ h)) = g * (S * g ^ h) + g * (S * 2 ^ h) := by ring
  rw [e1, e2]
  omega

end RangeLIS.Short
