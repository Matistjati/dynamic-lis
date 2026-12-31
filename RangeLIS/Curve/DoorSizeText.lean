import RangeLIS.Curve.DoorSizeWhole
import RangeLIS.Curve.ETopStatements

/-!
# The size of the stored numbers, part 3: for the program of the theorem

**Paper:** `sec:formal`, "The size of the numbers".

**`curveText_frame_small`**: for the program `curveText` of `CurveText`, with the limits `capsOf` that it is given: there is a `c` that depends on the constants `C`, `a`, `ε` only, such that for every array of `n ≥ 1` integers, **every tape**, every policy and every `t`, after `t` operations all numbers of the file and of the frame are at most `(n+t+2)^c`.

**Not covered**: the group (the field `live`), about which nothing is said here; the values of the array; lengths of arrays; numbers inside of one operation; the program from scratch for `n < n₀` (it stores the array only).  **Condition** `hE`: an epoch has at most `n` events; `Plan.Fits.epoch` gives it for the plans of the theorem and large `n`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open RangeLIS.BelowHalf (Policy)
open RangeLIS.Curve.Ind

/-- A rounded real power is at most a natural power. -/
theorem ceil_small (C x : ℝ) : ∃ m : ℕ, ∀ n : ℕ, 1 ≤ n → ⌈C * (n : ℝ) ^ x⌉₊ ≤ (n + 2) ^ m := by
  obtain ⟨i, hi⟩ := exists_nat_ge x
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  refine ⟨j + i, fun n hn => Nat.ceil_le.2 ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have p : (n : ℝ) ^ x ≤ ((n : ℝ) + 2) ^ i := by
    calc (n : ℝ) ^ x ≤ (n : ℝ) ^ (i : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 hi
      _ = (n : ℝ) ^ i := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) i
  have q : (2 : ℝ) ^ j ≤ ((n : ℝ) + 2) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
  push_cast
  rw [pow_add]
  exact mul_le_mul (hj.le.trans q) p (by positivity) (by positivity)

/-- **The limits that the program is given.** -/
theorem caps_small (C a ε : ℝ) : ∃ m : ℕ, ∀ (P : Rates.Plan) (c k n : ℕ), 1 ≤ n → P.E (c * DynLIS.CubeOuter.lg n ^ k) n ≤ n → capsN ((n + 2) ^ m) (capsOf P c k C a ε n) := by
  obtain ⟨m₁, h₁⟩ := ceil_small C a
  obtain ⟨m₂, h₂⟩ := ceil_small C (1 + ε)
  obtain ⟨m₃, h₃⟩ := ceil_small C (Rates.curve a + ε)
  refine ⟨m₁ + m₂ + m₃ + 1, fun P c k n hn hE => ?_⟩
  have up : ∀ {i : ℕ}, i ≤ m₁ + m₂ + m₃ + 1 → (n + 2) ^ i ≤ (n + 2) ^ (m₁ + m₂ + m₃ + 1) := fun h => Nat.pow_le_pow_right (by omega) h
  exact ⟨hE.trans ((show n ≤ (n + 2) ^ 1 by rw [pow_one]; omega).trans (up (by omega))), (h₁ n hn).trans (up (by omega)), (h₂ n hn).trans (up (by omega)), (h₃ n hn).trans (up (by omega))⟩

/-- **The file and the frame of the program of the theorem, on every tape**: after `t` operations every number is at most `(n+t+2)^c`.  About the group nothing is said. -/
theorem curveText_frame_small (C a ε : ℝ) : ∃ e : ℕ, ∀ (Φ : ℕ → Step) (P : Rates.Plan) (b c k : ℕ) (L : List ℤ), 0 < L.length → P.E (c * DynLIS.CubeOuter.lg L.length ^ k) L.length ≤ L.length →
    ∀ (w : List Bool) (π : Policy), π.Valid L.length → ∀ t : ℕ,
      let V := curveText Φ P b c k C a ε L.length
      let r := V.reach π t (V.start w L).val []
      let M := (L.length + t + 2) ^ e
      stateN (M : ℤ) M M M r.1 := by
  obtain ⟨m, h⟩ := caps_small C a ε
  exact ⟨m + 9, fun Φ P b c k L hL hE w π hπ t => curve_frame_poly _ b _ L hL (h P c k _ hL hE) w hπ t⟩

end RangeLIS.Curve.Top
