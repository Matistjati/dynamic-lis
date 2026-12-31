import RangeLIS.Machine.BlocksOps
import RangeLIS.Machine.BlocksSafeStore

/-!
# The numbers of an operation fit (2): the hypothesis `Room`

`Far σ = 2 ^ (L / 2)`: the bound of `Setting.Half` on a machine. `Room σ B A`: some number does not fit, so `σ` is like a machine, and a polynomial in the bounds `B` (coordinates, sizes, depths) and `A` (sums) of the
size theorems is at most `Far σ`. This is the only hypothesis on `σ` in the theorems about the operations.

A function that is given to an operation must be right at all arguments up to `Far σ`, so numbers up to a small multiple of `Far σ` occur, whatever the operation asks. They fit: `far_top`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter

variable {σ : Setting} {A B : ℤ}

def Far (σ : Setting) : ℤ := 2 ^ (σ.L / 2)

theorem far_pos : 1 ≤ Far σ := one_le_pow₀ (by norm_num)

theorem far_top (σ : Setting) : 2 ^ 100 * Far σ ≤ Top σ := by
  have := σ.pos
  unfold Far Top
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Room for the numbers of an operation.** -/
structure Room (σ : Setting) (B A : ℤ) : Prop where
  real : ∃ y, σ.fits y = false
  one : 1 ≤ B
  sums : 0 ≤ A
  far : 2 ^ 20 * (B + 1) ^ 4 * (A + 1) ≤ Far σ

theorem Room.half (h : Room σ B A) {z : ℤ} : σ.Half z ↔ |z| ≤ Far σ := by
  obtain ⟨y, hy⟩ := h.real
  rw [Setting.half_iff hy, ← Int.natCast_natAbs]
  unfold Far
  exact_mod_cast Iff.rfl

/-- What `omega` needs. -/
theorem Room.lin (h : Room σ B A) : 2 ^ 20 * (B + 1) ≤ Far σ ∧ 2 ^ 20 * (A + 1) ≤ Far σ ∧ 2 ^ 20 * ((B + 1) ^ 2 * (A + 1)) ≤ Far σ ∧ 2 ^ 20 * (B + 1) ^ 2 ≤ Far σ ∧ 2 ^ 20 * (B + 1) ^ 4 ≤ Far σ := by
  have h1 := h.one; have h2 := h.sums; have h3 := h.far
  have b2 : 1 ≤ (B + 1) ^ 2 := one_le_pow₀ (by omega)
  have b1 : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
  have b4 : (B + 1) ^ 4 = (B + 1) ^ 2 * (B + 1) ^ 2 := by ring
  have c4 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := by rw [b4]; exact le_mul_of_one_le_left (by omega) b2
  have d1 : (B + 1) ^ 4 ≤ (B + 1) ^ 4 * (A + 1) := le_mul_of_one_le_right (by omega) (by omega)
  have d2 : (B + 1) ^ 2 * (A + 1) ≤ (B + 1) ^ 4 * (A + 1) := mul_le_mul_of_nonneg_right c4 (by omega)
  have d3 : A + 1 ≤ (B + 1) ^ 2 * (A + 1) := le_mul_of_one_le_left (by omega) b2
  rw [mul_assoc] at h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem Room.mono {B' A' : ℤ} (h : Room σ B' A') (h1 : 1 ≤ B) (hB : B ≤ B') (h2 : 0 ≤ A) (hA : A ≤ A') : Room σ B A :=
  ⟨h.real, h1, h2, le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) (by omega) 4) (by norm_num)) (by omega) (by omega) (by positivity)) h.far⟩

theorem half_in {z : ℤ} (h : |z| ≤ Far σ) : σ.Half z := .inl (by
  rw [← Int.natCast_natAbs] at h
  unfold Far at h
  exact_mod_cast h)

theorem fit_nat {a : ℕ} (h : (a : ℤ) ≤ Top σ) : σ.fits a = true := fit (by have := top_big σ; omega) h

/-- Numbers up to a small multiple of `Far σ` fit. -/
theorem fit_far {z : ℤ} (h : |z| ≤ 2 ^ 100 * Far σ) : σ.fits z = true := fit_abs (h.trans (far_top σ))

/-- `fits` from linear bounds; the facts about `Far σ` and `Top σ` have to be at hand. -/
macro "far" : tactic => `(tactic| (refine fit_far ?_; rw [abs_le]; constructor <;> omega))

end RangeLIS.Machine.BlocksSafe
