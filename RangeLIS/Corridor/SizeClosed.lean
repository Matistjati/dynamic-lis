module

public import RangeLIS.Corridor.SizeMain

/-!
# The size of the numbers in the deterministic range-LIS program: closed forms

* `stored_small_fixed`: the period is a number `E ≥ 1` that the program is given.
* `stored_small_root`: the period is `⌊√n⌋ + 1`, computed by the program (`Wrap.rootPer`). These are the two programs of `RangeLIS.Headline.CorridorWorst`.
* `stored_bits`: with `L = lg n = ⌊log₂ (n + 2)⌋ + 1`, **every number that is stored has at most `150 L + 3` bits**, as long as the period is at most `n + 1`, no assignment had a position above
  `2 ^ (150 L + 2)`, and there were fewer than `2 ^ (150 L + 1)` assignments. (A number at most `2 ^ e` has at most `e + 1` bits; the components of keys have a sign, and are at most `2 n + 2`.) For any
  polynomial number of assignments: `stored_poly` in `SizeList.lean`.

`phi_le`: `Φ = 2 ^ (149 ⌊√(L · lg L)⌋) ≤ 2 ^ (149 L)`. This is polynomial in `n`; `Φ` is also below every power `n^ε` up to a constant (`phi_subpoly`), so the budget is `O(n^{1 + ε})`.

Exceptions as in `Words.state`: values of the array. What is not said: see the header of `SizeMain.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor

/-- `⌊√(L · lg L)⌋ ≤ L`. -/
theorem rt_le (n : ℕ) : rt n ≤ lg n := by
  have h : lg n * lg (lg n) < (lg n + 1) * (lg n + 1) := by
    have := Nat.mul_le_mul_left (lg n) (lg_le (lg n)); nlinarith
  exact Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 h)

theorem phi_le (c n : ℕ) : Phi c n ≤ 2 ^ (c * lg n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (rt_le n))

namespace Worst

open Steps Wrap

/-- The bound for the steps, with `N = 2 ^ lg n`. -/
theorem steps_le {n E : ℕ} (hE : E ≤ n + 1) : (n + 1) * (Phi 149 n + 2) + 2 * E + 5 ≤ 2 ^ (150 * lg n + 1) := by
  have h1 := phi_le 149 n
  have h2 := lt_two_pow_lg n
  have h3 := two_le_lg n
  have e : 2 ^ (150 * lg n + 1) = 2 * (2 ^ lg n * 2 ^ (149 * lg n)) := by rw [← pow_add, ← pow_succ']; congr 1; ring
  have h4 : 2 ^ 4 ≤ 2 ^ (149 * lg n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e]
  generalize 2 ^ lg n = N at *
  generalize 2 ^ (149 * lg n) = F at *
  calc (n + 1) * (Phi 149 n + 2) + 2 * E + 5 ≤ N * (F + 2) + 2 * N + 5 := by
        have := Nat.mul_le_mul (show n + 1 ≤ N by omega) (Nat.add_le_add_right h1 2); omega
    _ ≤ 2 * (N * F) := by nlinarith

theorem two_n_le (n : ℕ) : 2 * n + 2 ≤ 2 ^ (lg n + 1) := by have := lt_two_pow_lg n; rw [pow_succ]; omega

/-- **The period is given.** -/
theorem stored_small_fixed (a₀ : Arr) {n E X : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) (ops : List (ℕ × Option ℤ)) (hX : ∀ o ∈ ops, o.1 ≤ X) :
    Words.state (2 * n + 2) X E (ops.length / E + 2) ((n + 1) * (Phi 149 n + 2) + 2 * E + 5) (run corridor (fixed E) (phiS 149) a₀ ops) :=
  stored_small a₀ hn hE (fixed_val E n) ops hX

/-- **The period is `⌊√n⌋ + 1`**, computed by the program. -/
theorem stored_small_root (a₀ : Arr) {n X : ℕ} (hn : a₀.length = n) (ops : List (ℕ × Option ℤ)) (hX : ∀ o ∈ ops, o.1 ≤ X) :
    Words.state (2 * n + 2) X (n + 1) (ops.length / (Nat.sqrt n + 1) + 2) ((n + 1) * (Phi 149 n + 4) + 5) (run corridor rootPer (phiS 149) a₀ ops) := by
  have h := Nat.sqrt_le_self n
  refine stored_in a₀ hn (by omega) (rootPer_val n) le_rfl (by omega) ?_ ops hX
  rw [show (n + 1) * (Phi 149 n + 4) = (n + 1) * (Phi 149 n + 2) + 2 * (n + 1) by ring]; omega

/-- **`O(log n)` bits for every number.** -/
theorem stored_bits (a₀ : Arr) {n E : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) (hE' : E ≤ n + 1) {per : ℕ → Steps ℕ} (hp : (per n).val = E) (ops : List (ℕ × Option ℤ)) :
    let M := 2 ^ (150 * lg n + 2)
    (∀ o ∈ ops, o.1 ≤ M) → 2 * ops.length < M → Words.state M M M M M (run corridor per (phiS 149) a₀ ops) := by
  intro M hX hs
  have e : M = 2 * 2 ^ (150 * lg n + 1) := pow_succ' _ _
  have h1 := steps_le hE'
  have h2 : 2 ^ (lg n + 1) ≤ 2 ^ (150 * lg n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := two_n_le n
  have h4 : ops.length / E ≤ ops.length := Nat.div_le_self _ _
  have h5 := (stored_in a₀ hn hE hp (B := M) (P := M) (C := M) (by omega) (by omega) (by omega) ops hX)
  have h6 : ops.length / E + 2 ≤ M := by omega
  exact ⟨h5.1, ⟨h5.2.1.1, h5.2.1.2.1, fun s hs => (h5.2.1.2.2.1 s hs).trans h6, h5.2.1.2.2.2.trans h6⟩, h5.2.2⟩

end Worst

end RangeLIS.Corridor
