import RangeLIS.Short.ShortLists
import RangeLIS.Short.ShortListsPrompt

/-!
# Short proof, lists 3: above one third, and one level

**Paper:** `cor:lists` for `thm:above-third` and `thm:one-level`.

| text | here |
|---|---|
| "for all integers `n ≥ 2` and `S` with `n^(1/3+ε) ≤ S ≤ n`", `0 < ε ≤ 1/6`, `κ = κ_B/ε`, `κ_B` depends on `B` only | `AboveListsShort`: `b`, `κ_B` before `ε`; `κ ≤ κ_B/ε` |
| "we use `2X` in place of `n` and `min(5S, 2X)` in place of `S`" | `lessS S N = min (5 S) N` for `N = 2 slotN n` |
| "the factor `Õ(1)` for the updates only makes `κ` larger" | `κ + 2` in place of `κ` |

**`short_above_lists`**: the counterpart of `above_lists`; `lists_one` and the numbers are those of `Curve/AAboveLists.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap
open RangeLIS.Gap (slotN)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (lessS less_range less_query one_le_S)

/-- **cor:lists for thm:above-third**: the first `m` updates together `m S log^κ n` for every `m` and every outcome (`ListsPrompt`), each query `√(n/S) log^κ n`. -/
def AboveListsShort (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∃ (N : HighConsts) (κ : ℕ) (D : ℝ), (κ : ℝ) ≤ κB / ε ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → let L := Real.logb 2 n ^ κ; let bits := highBits b N (2 * slotN n) (lessS S (2 * slotN n))
    (bits : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      ListsBounds (listOf (fun m => highText O b N m (lessS S m)) n z) (listMem (fun m => HighStores O b N m (lessS S m)) n z) z B D bits n (n * L) (S * L) (√((n : ℝ) / S) * L) ∧
      ListsPrompt (listOf (fun m => highText O b N m (lessS S m)) n z) z D bits n (S * L)

/-- For any programs `P m T` for arrays with `m` places and a given number `T`. -/
theorem above_lists_from {P : ℕ → ℕ → BelowHalf.Service (List Bool)} {Q : ℕ → ℕ → PaperText.Below.Trade.Stored} {nb : ℕ → ℕ → ℕ} {ε B D₀ : ℝ} {κ : ℕ} (hB : 1 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (H : ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → (nb n S : ℝ) ≤ D₀ * Real.logb 2 n ^ 6 ∧
      SharpBounds (P n S) (Q n S) (B + 3) D₀ (nb n S) n (n * Real.logb 2 n ^ κ) (S * Real.logb 2 n ^ κ) (√((n : ℝ) / S) * Real.logb 2 n ^ κ)) :
    ∃ D' : ℝ, ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → let L := Real.logb 2 n ^ (κ + 2); let bits := nb (2 * slotN n) (lessS S (2 * slotN n))
      (bits : ℝ) ≤ D' * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
        ListsBounds (listOf (fun m => P m (lessS S m)) n z) (listMem (fun m => Q m (lessS S m)) n z) z B D' bits n (n * L) (S * L) (√((n : ℝ) / S) * L) ∧
        ListsPrompt (listOf (fun m => P m (lessS S m)) n z) z D' bits n (S * L) := by
  obtain ⟨D, hD₀⟩ : ∃ D, D = |D₀| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hD₀]; exact abs_nonneg _
  have le : D₀ ≤ D := by rw [hD₀]; exact le_abs_self _
  obtain ⟨E, hE'⟩ : ∃ E, E = D * 6 ^ κ := ⟨_, rfl⟩
  have hE : 0 ≤ E := by rw [hE']; positivity
  obtain ⟨D', hd⟩ : ∃ D', D' = 46656 * D + 300 * E + 1000 := ⟨_, rfl⟩
  have hD' : 0 ≤ D' := by rw [hd]; positivity
  refine ⟨D', fun n S hn hS hS' => ?_⟩
  have mε : min ε (1 / 6) = ε := min_eq_left hε'
  obtain ⟨N2, -, N24, -⟩ := slots_facts hn
  have rg := less_range hn hS hε
  rw [mε] at rg
  obtain ⟨T1, T2⟩ := H (2 * slotN n) (lessS S (2 * slotN n)) N2 rg (min_le_right _ _)
  obtain ⟨l0, l1⟩ := log_slots hn
  obtain ⟨o1, o2⟩ := odds_slots hn hB
  have L1 := one_logb hn
  have lgL : (lg n : ℝ) ≤ 3 * Real.logb 2 n := (PaperText.E.lg_le_log hn).1
  have s1 := one_le_S hn hS hε
  have sn : (S : ℝ) ≤ n := by exact_mod_cast hS'
  have w1 : 1 ≤ √((n : ℝ) / S) := Real.one_le_sqrt.2 ((one_le_div (by linarith)).2 sn)
  have w3 := less_query hn hS hε hS'
  have ss : ((lessS S (2 * slotN n) : ℕ) : ℝ) ≤ 5 * S := by exact_mod_cast min_le_left (5 * S) (2 * slotN n)
  intro Lk bits
  change (bits : ℝ) ≤ D₀ * _ at T1
  have hLk : Lk = Real.logb 2 (n : ℝ) ^ (κ + 2) := rfl
  rw [hLk]
  have T3 := CurveBounds.up T2.1 le (by positivity) (by positivity) (by positivity)
  have T4 := T2.2.more le (by positivity)
  generalize Real.logb 2 (n : ℝ) = L at *
  generalize √((n : ℝ) / S) = w at *
  generalize Real.logb 2 ((2 * slotN n : ℕ) : ℝ) = LN at *
  have k1 : 1 ≤ L ^ κ := one_le_pow₀ L1
  have k2 : 1 ≤ L ^ 2 := one_le_pow₀ L1
  have kk : L ^ (κ + 2) = L ^ κ * L ^ 2 := pow_add L κ 2
  have k3 : L ^ κ ≤ L ^ (κ + 2) := pow_le_pow_right₀ L1 (by omega)
  have k4 : L ^ 2 ≤ L ^ (κ + 2) := pow_le_pow_right₀ L1 (by omega)
  have k5 : L ≤ L ^ 2 := by nlinarith
  have up : ∀ x y : ℝ, 0 ≤ x → x ≤ y → D * (x * LN ^ κ) ≤ E * (y * L ^ κ) := fun x y hx hy => by
    calc _ ≤ D * (y * (6 * L) ^ κ) := mul_le_mul_of_nonneg_left (mul_le_mul hy (pow_le_pow_left₀ l0 l1 κ) (by positivity) (hx.trans hy)) hD
      _ = _ := by rw [mul_pow, hE']; ring
  refine ⟨?_, fun z => ?_⟩
  · have b1 : (bits : ℝ) ≤ D * LN ^ 6 := T1.trans (mul_le_mul_of_nonneg_right le (by positivity))
    calc _ ≤ D * (6 * L) ^ 6 := b1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 l1 6) hD)
      _ = 46656 * D * L ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hd]; linarith) (by positivity)
  have third : 5 * (lg n : ℝ) ^ 2 * (D * (((lessS S (2 * slotN n) : ℕ) : ℝ) * LN ^ κ) + 21) ≤ D' * (S * L ^ (κ + 2)) := by
    have u := up _ _ (Nat.cast_nonneg _) ss
    have a1 : (1 : ℝ) ≤ S * L ^ κ := one_le_mul_of_one_le_of_one_le s1 k1
    have a2 : (lg n : ℝ) ^ 2 ≤ 9 * L ^ 2 := by
      calc _ ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) lgL 2
        _ = _ := by ring
    calc _ ≤ 5 * (9 * L ^ 2) * ((5 * E + 21) * (S * L ^ κ)) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = (225 * E + 945) * (S * L ^ (κ + 2)) := by rw [kk]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hd]; linarith) (by positivity)
  refine ⟨Facts.lists (by positivity) (lists_one (S := fun m => P m (lessS S m)) (St := fun m => Q m (lessS S m)) z (by omega) (by positivity) (by positivity) (by positivity) T3 o1 o2 ?_ ?_ ?_), lists_prompt (S := fun m => P m (lessS S m)) z (by omega) (by positivity) T4 third⟩
  · have u := up _ _ (Nat.cast_nonneg _) N24
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have a1 : (n : ℝ) * L ^ κ ≤ n * L ^ (κ + 2) := mul_le_mul_of_nonneg_left k3 n0
    have a2 : (n : ℝ) ≤ n * L ^ (κ + 2) := le_mul_of_one_le_right n0 (k1.trans k3)
    have a3 := mul_le_mul_of_nonneg_left a1 hE
    have a4 : (24 * E + 300) * (n * L ^ (κ + 2)) ≤ D' * (n * L ^ (κ + 2)) := mul_le_mul_of_nonneg_right (by rw [hd]; linarith) (by positivity)
    linarith
  · exact third
  · have u := up _ _ (Real.sqrt_nonneg _) w3
    have w0 : 0 ≤ w := by linarith
    have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 w0) hE
    have a4 : L ^ (κ + 2) ≤ w * L ^ (κ + 2) := le_mul_of_one_le_left (by positivity) w1
    have a5 : (3 * E + 11) * (w * L ^ (κ + 2)) ≤ D' * (w * L ^ (κ + 2)) := mul_le_mul_of_nonneg_right (by rw [hd]; linarith) (by positivity)
    linarith

theorem above_lists_of {O : Nums → Outer} (h : AboveShort O) : AboveListsShort O := by
  intro B hB
  obtain ⟨b, κB, hb⟩ := h (B + 3) (by linarith)
  refine ⟨b, κB + 1, fun ε hε hε' => ?_⟩
  obtain ⟨N, κ, D₀, hκ, H⟩ := hb ε hε hε'
  obtain ⟨D', F⟩ := above_lists_from (P := highText O b N) (Q := HighStores O b N) (nb := highBits b N) hB hε hε' H
  refine ⟨N, κ + 2, D', ?_, F⟩
  rw [le_div_iff₀ hε] at hκ ⊢
  push_cast; linarith

/-- **cor:lists for thm:above-third.** -/
theorem short_above_lists {P : Pieces} (h : P.Ok) : AboveListsShort P.all.outer := above_lists_of (short_above h)

end RangeLIS.Short
