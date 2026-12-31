module

public import RangeLIS.LowerWhole.TapesVote

/-!
# One polynomial clock for every fixed legal stream

The clock depends only on the common bound for array length and stream length.
The actual expectation still has separate preprocessing, assignment and report charges.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

def Clock (W d : ℕ) (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop :=
  ∀ (h N t r : ℕ), 1 ≤ N → N ≤ h → t ≤ h → r ≤ h →
    KP * (N : ℝ) ^ cP + t * U N + r * Q N ≤ ((W * (h + 1) ^ d : ℕ) : ℝ)

/-- No evaluation of the rate functions is needed in the simulation. -/
theorem clock_exists {a b : ℝ} {U Q : ℕ → ℝ} (hU : Rate U a) (hQ : Rate Q b)
    (cP KP : ℝ) : ∃ W d : ℕ, Clock W d cP KP U Q := by
  let k := ⌈max cP (max a b)⌉₊ + 1
  have hk : max cP (max a b) < (k : ℝ) := by
    unfold k
    push_cast
    linarith [Nat.le_ceil (max cP (max a b))]
  obtain ⟨c, hc, hU', hQ'⟩ := rates hU hQ
    (lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hk)
    (lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hk)
  obtain ⟨W, hW⟩ := exists_nat_ge (|KP| + 2 * c)
  refine ⟨W, k + 1, ?_⟩
  intro h N t r hn hl ht hr
  let z := (((h + 1) ^ k : ℕ) : ℝ)
  have he : (N : ℝ) ^ (k : ℝ) ≤ z := by
    rw [Real.rpow_natCast]
    unfold z
    exact_mod_cast Nat.pow_le_pow_left (show N ≤ h + 1 by omega) k
  have hp : KP * (N : ℝ) ^ cP ≤ |KP| * z :=
    mul_le_mul (le_abs_self _) ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      ((le_max_left _ _).trans hk.le)).trans he) (by positivity) (abs_nonneg _)
  have hu : U N ≤ c * z := (hU' N hn).trans (mul_le_mul_of_nonneg_left he hc)
  have hq : Q N ≤ c * z := (hQ' N hn).trans (mul_le_mul_of_nonneg_left he hc)
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hm : (1 : ℝ) ≤ ↑(h + 1 : ℕ) := Nat.one_le_cast.mpr (by omega)
  have hp' := mul_le_mul_of_nonneg_right hm (mul_nonneg (abs_nonneg KP) hz)
  have hu' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (ht.trans (Nat.le_succ _))) (mul_nonneg hc hz)
  have hq' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (hr.trans (Nat.le_succ _))) (mul_nonneg hc hz)
  rw [pow_succ, Nat.cast_mul, Nat.cast_mul]
  change _ ≤ (W : ℝ) * (z * ↑(h + 1 : ℕ))
  have hw := mul_le_mul_of_nonneg_right hW (mul_nonneg hz (Nat.cast_nonneg (α := ℝ) (h + 1)))
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) r)]

theorem Clock.writes {W d h N t : ℕ} {cP KP : ℝ} {U : ℕ → ℝ}
    (hc : Clock W d cP KP U (fun _ => 0)) (hn : 1 ≤ N) (hl : N ≤ h) (ht : t ≤ h) :
    KP * (N : ℝ) ^ cP + t * U N ≤ ((W * (h + 1) ^ d : ℕ) : ℝ) := by
  simpa only [mul_zero, add_zero] using hc h N t 0 hn hl ht (Nat.zero_le _)

noncomputable def overhead (U : ℕ → ℝ) (N : ℕ) := 3 * U N + 1

theorem rate_overhead {U : ℕ → ℝ} {a : ℝ} (hU : Rate U a) (ha : 0 ≤ a) : Rate (overhead U) a := by
  intro a' h
  obtain ⟨c, hc⟩ := hU a' h
  refine ⟨3 * c + 1, fun N hn => ?_⟩
  have := Real.one_le_rpow (show (1 : ℝ) ≤ N by exact_mod_cast hn) (ha.trans h.le)
  unfold overhead
  linarith [hc N hn]

theorem pre_charge {N : ℕ} (hn : 1 ≤ N) (cP KP : ℝ) :
    3 * (KP * (N : ℝ) ^ cP) + 1 ≤ (3 * |KP| + 1) * (N : ℝ) ^ max cP 0 := by
  have he : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hp := mul_le_mul (le_abs_self KP)
    (Real.rpow_le_rpow_of_exponent_le he (le_max_left cP 0)) (by positivity) (abs_nonneg KP)
  linarith [Real.one_le_rpow he (le_max_right cP 0)]

theorem paid_charge {N t r : ℕ} (hn : 1 ≤ N) (cP KP : ℝ) (U Q : ℕ → ℝ) :
    3 * (KP * (N : ℝ) ^ cP + t * U N + r * Q N) + (((t + r : ℕ) : ℝ) + 1) ≤
      (3 * |KP| + 1) * (N : ℝ) ^ max cP 0 + t * overhead U N + r * overhead Q N := by
  unfold overhead
  push_cast
  linarith [pre_charge hn cP KP]

theorem write_charge {N t : ℕ} (hn : 1 ≤ N) (cP KP : ℝ) (U : ℕ → ℝ) :
    3 * (KP * (N : ℝ) ^ cP + t * U N) + (t + 1 : ℝ) ≤
      (3 * |KP| + 1) * (N : ℝ) ^ max cP 0 + t * overhead U N := by
  unfold overhead
  linarith [pre_charge hn cP KP]

end Tapes
end RangeLIS.Lower.Whole
