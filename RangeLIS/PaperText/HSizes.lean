import RangeLIS.PaperText.QSizes

/-!
# `lem:sizes` (a section of an earlier version of the text), all parts in one theorem

`Sized` (`QSizes.lean`) is the list that the other proofs use.  It has neither `E ≤ RS` nor `R ≤ S`, and the last part is there about the sum `R⁴ + ⌊√⌊n/S⌋⌋`.  Here is the lemma as the text has it.

* **`sizes_are`**: the numbers of the programs are the numbers of (eq:sizes): `R = ⌈n/S²⌉`, `E = ⌈n/S⌉`, `H = SR²`, `G = min(⌊S/2⌋, R³)`.
* **`lem_sizes`**: (a) to (e), with the factor 16.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade

/-- The upward division of the programs is `⌈n/k⌉`. -/
theorem ceil_is (n k : ℕ) (hk : 1 ≤ k) : (n + (k - 1)) / k = ⌈(n : ℝ) / (k : ℝ)⌉₊ := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_antisymm
  · have h : (n : ℝ) ≤ (⌈(n : ℝ) / k⌉₊ : ℝ) * k := (div_le_iff₀ k0).1 (Nat.le_ceil _)
    have h : n ≤ ⌈(n : ℝ) / k⌉₊ * k := by exact_mod_cast h
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hk).2 ?_)
    rw [Nat.succ_mul]; omega
  · refine Nat.ceil_le.2 ((div_le_iff₀ k0).2 ?_)
    have h := Nat.lt_div_mul_add (a := n + (k - 1)) hk
    exact_mod_cast (by omega : n ≤ (n + (k - 1)) / k * k)

/-- **(eq:sizes)**: "`R = ⌈n/S²⌉`, `E = ⌈n/S⌉`, `H = SR²`, `G = min(⌊S/2⌋, R³)`." -/
theorem sizes_are (n S : ℕ) (hS : 1 ≤ S) :
    sizeR n S = ⌈(n : ℝ) / (S : ℝ) ^ 2⌉₊ ∧ sizeE n S = ⌈(n : ℝ) / (S : ℝ)⌉₊ ∧ sizeH n S = S * sizeR n S ^ 2 ∧ sizeG n S = min (S / 2) (sizeR n S ^ 3) := by
  refine ⟨?_, ceil_is n S hS, by unfold sizeH; rw [pow_two], by unfold sizeG; congr 1; ring⟩
  have := ceil_is n (S ^ 2) (Nat.one_le_pow _ _ hS)
  push_cast at this
  rw [sizeR_eq]; exact this

/-- **`lem:sizes`**, for `2 ≤ S ≤ n` and `n³ ≤ S⁷`:
"(a) `n ≤ RS²` and `n ≤ ES ≤ 2n`.  (b) `E ≤ RS ≤ H`, `E ≤ S²` and `R ≤ S`.  (c) `2G ≤ S`, `R³ ≤ 8S`, `HR ≤ 8S²` and `HR ≤ 24SG`.  (d) If `r ≤ n/H`, then `rR ≤ S`. In particular `r ≤ S`.  (e) `GR ≤ R⁴ ≤ 16((n/S²)⁴ + √(n/S))`."
The quotients and the root in (d) and (e) are real numbers.  Difference to the text: none. -/
theorem lem_sizes {n S : ℕ} (h2 : 2 ≤ S) (hn : S ≤ n) (hp : n ^ 3 ≤ S ^ 7) :
    let R := sizeR n S; let E := sizeE n S; let H := sizeH n S; let G := sizeG n S
    (n ≤ R * S ^ 2 ∧ n ≤ E * S ∧ E * S ≤ 2 * n) ∧
    (E ≤ R * S ∧ R * S ≤ H ∧ E ≤ S ^ 2 ∧ R ≤ S) ∧
    (2 * G ≤ S ∧ R ^ 3 ≤ 8 * S ∧ H * R ≤ 8 * S ^ 2 ∧ H * R ≤ 24 * (S * G)) ∧
    (∀ r : ℕ, (r : ℝ) ≤ (n : ℝ) / (H : ℝ) → r * R ≤ S ∧ r ≤ S) ∧
    G * R ≤ R ^ 4 ∧ (R : ℝ) ^ 4 ≤ 16 * (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / (S : ℝ))) := by
  intro R E H G
  have z := sized ⟨h2, hn, hp⟩
  obtain ⟨s1, -, s3, s4⟩ := sizes_are n S (by omega)
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have R1 : 1 ≤ R := z.R_one
  have H1 : (0 : ℝ) < H := by exact_mod_cast z.H_pos
  have ER : E ≤ R * S := by
    have e : S * E < S * (R * S + 1) := by
      have a : S * E ≤ n + (S - 1) := by change S * sizeE n S ≤ _; unfold sizeE; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
      have b : n ≤ R * S ^ 2 := z.wide
      calc S * E < R * S ^ 2 + S := by omega
        _ = _ := by ring
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left e)
  have RS : R ≤ S := by
    by_contra h
    have a : (S + 1) ^ 3 ≤ 8 * S := (Nat.pow_le_pow_left (not_le.1 h) 3).trans z.R_cube
    have b : 4 * S ≤ S * S * S := by nlinarith
    have : (S + 1) ^ 3 = S * S * S + 3 * (S * S) + 3 * S + 1 := by ring
    nlinarith
  refine ⟨⟨z.wide, by rw [Nat.mul_comm]; exact z.epoch, by rw [Nat.mul_comm]; exact z.epoch'⟩, ⟨ER, ?_, z.E_le_P, RS⟩, ⟨z.G_half, z.R_cube, z.first, z.save⟩, fun r hr => ?_, ?_, ?_⟩
  · change R * S ≤ sizeH n S
    rw [s3, Nat.mul_comm R]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  · have a : r * H ≤ n := by exact_mod_cast (le_div_iff₀ H1).1 hr
    have b : r * R ≤ S := z.pivots r n a le_rfl
    exact ⟨b, (Nat.le_mul_of_pos_right _ R1).trans b⟩
  · change sizeG n S * R ≤ R ^ 4
    rw [s4]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (le_of_eq (by ring))
  · -- "`R ≤ 2max(1, n/S²)`, and `n/S ≥ 1`."
    set x : ℝ := (n : ℝ) / (S : ℝ) ^ 2 with hx
    have x0 : 0 ≤ x := by positivity
    have q1 : (1 : ℝ) ≤ √((n : ℝ) / S) := by
      rw [Real.one_le_sqrt, one_le_div S0]; exact_mod_cast hn
    have rl : (R : ℝ) ≤ 2 * max 1 x := by
      have c : (R : ℝ) < x + 1 := by change ((sizeR n S : ℕ) : ℝ) < _; rw [s1]; exact Nat.ceil_lt_add_one x0
      rcases le_total x 1 with h | h
      · have : R < 2 := by exact_mod_cast (show (R : ℝ) < 2 by linarith)
        have : (R : ℝ) ≤ 1 := by exact_mod_cast (by omega : R ≤ 1)
        rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith
    have m4 : (max 1 x) ^ 4 ≤ x ^ 4 + 1 := by
      rcases le_total x 1 with h | h
      · rw [max_eq_left h]; have : 0 ≤ x ^ 4 := by positivity
        linarith
      · rw [max_eq_right h]; linarith
    calc (R : ℝ) ^ 4 ≤ (2 * max 1 x) ^ 4 := by gcongr
      _ = 16 * (max 1 x) ^ 4 := by ring
      _ ≤ 16 * (x ^ 4 + √((n : ℝ) / S)) := by gcongr; linarith

end RangeLIS.PaperText.Below.Trade
