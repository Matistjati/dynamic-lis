import RangeLIS.Machine.Cert

/-!
# Where a function may be called, if nothing else says it

The type of an operation that is given a function says at which arguments this function is called (its domain). If a definition only passes such an operation on, nothing determines this domain. For the definitions
named by `half_domains` (`Translate.lean`, `closeResult`) the translator then takes: all numbers up to `2 ^ (L / 2)`, and no condition for other types. The one who calls the operation shows that its function is
right there; the operation has to show that it stays there.

**The second case of `Half`** (in a setting where every integer fits there is no condition). Such a setting is no machine; it is meant for proofs about jobs that are stopped before their end, whose numbers are not known to fit. As soon as one
number does not fit, `Half` is the inequality (`half_iff`), so for every setting that matches a machine this case does not occur (`Sim.Matches.half_iff` in `BlocksTest.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

/-- A number of at most half a word, or: every number fits. -/
def Setting.Half (σ : Setting) (z : ℤ) : Prop := z.natAbs ≤ 2 ^ (σ.L / 2) ∨ ∀ y : ℤ, σ.fits y = true

variable {σ : Setting}

theorem Setting.half_room (σ : Setting) {c : ℕ} (hc : c ≤ 2 ^ 500) : c * 2 ^ (σ.L / 2) ≤ 2 ^ (σ.L - 1) := by
  have := σ.pos
  calc c * 2 ^ (σ.L / 2) ≤ 2 ^ 500 * 2 ^ (σ.L / 2) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (500 + σ.L / 2) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem Setting.Half.of_le {z : ℤ} (h : z.natAbs ≤ 2 ^ (σ.L / 2)) : σ.Half z := Or.inl h

theorem Setting.Half.fits {z : ℤ} (h : σ.Half z) : σ.fits z = true :=
  h.elim (fun h => σ.small z (h.trans (Nat.pow_le_pow_right (by norm_num) (by have := σ.pos; omega)))) fun h => h z

/-- To show that a number made from `z` fits, use the inequality. -/
theorem Setting.Half.use {z y : ℤ} (h : σ.Half z) (k : z.natAbs ≤ 2 ^ (σ.L / 2) → σ.fits y = true) : σ.fits y = true := h.elim k fun h => h y

theorem Setting.Half.map {z y : ℤ} (h : σ.Half z) (k : z.natAbs ≤ 2 ^ (σ.L / 2) → σ.Half y) : σ.Half y := h.elim k Or.inr

/-- If some number does not fit, `Half` is the inequality. -/
theorem Setting.half_iff {z y : ℤ} (hy : σ.fits y = false) : σ.Half z ↔ z.natAbs ≤ 2 ^ (σ.L / 2) := or_iff_left fun h => by simp [h y] at hy

end RangeLIS.Machine
