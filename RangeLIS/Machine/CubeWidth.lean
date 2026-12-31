import RangeLIS.Machine.CubePrepSafe

/-!
# The width of the random numbers, `Shared.width`

`width_safe`: all numbers that `widthOf` makes fit into a word, from the same hypothesis `Prep` as the rest of the preparation. `width_cert`: so `Shared.width T M` is a program of the machine for `T = side (N + 3)`, `M = T ^ 2`.

`cubeSpace` on the machine does not run it: a rank is a whole random word modulo a power of two (`rankOf`), so the width is not needed there. It is here since the headline theorem takes `Shared.width` as given.
It has no counted step of its own: it is a fixed number of operations, a logarithm (at most `L` machine steps each) and a power of two.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps V DirectLIS
open DynLIS.CubeOuter (side)
open DynLIS.CubeOuter.O8 (side_five side_cube_le)
open C.RangeLIS.Machine

variable {σ : Setting} {N q : ℕ}

theorem width_safe (h : Prep σ N q) : widthOf.Safe σ (side (N + 3)) (side (N + 3) ^ 2) := by
  have five := side_five (N + 3)
  have M0 : side (N + 3) ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
  have b := scale_le (N := N) ⟨Nat.log 2 (side (N + 3) ^ 2), Nat.lt_succ_self _⟩
  simp only at b
  have e : Hand.pow2 (Nat.log 2 (side (N + 3) ^ 2)) = 2 ^ Nat.log 2 (side (N + 3) ^ 2) := rfl
  have p := Nat.le_mul_of_pos_left (2 ^ Nat.log 2 (side (N + 3) ^ 2)) (show 0 < side (N + 3) by omega)
  have l := Nat.log_le_self 2 (800 * (side (N + 3) * 2 ^ Nat.log 2 (side (N + 3) ^ 2)) - 1)
  have sq : side (N + 3) ^ 2 ≤ 42 * (N + 3) := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (side_cube_le (n := N + 3) (by omega))
  have low : 2 ^ Nat.log 2 (side (N + 3) ^ 2) ≤ side (N + 3) ^ 2 := Nat.pow_log_le_self 2 M0
  refine ⟨h.nat (by omega), Hand.Tiny.of_lim (h.nat (by omega)), ?_, ?_, ?_, h.fits ?_⟩ <;> rw [e]
  · exact h.fits (by omega)
  · exact h.fits (by omega)
  · exact h.nat (by omega)
  · omega

/-- **`Shared.width` on the machine.** -/
theorem width_cert (slow : σ.Slow 1) (h : Prep σ N q) {n K k₀ k₁ : ℕ} {ρ c₀ c₁ : V} (hT : Cert σ n K ρ (side (N + 3)) c₀ (Ty.nat σ) k₀) (hM : Cert σ n K ρ (side (N + 3) ^ 2) c₁ (Ty.nat σ) k₁) (hK : widthOf.req ≤ K) :
    Cert σ n K ρ (Shared.width (side (N + 3)) (side (N + 3) ^ 2)) (seq (both c₀ c₁) widthOf.code) (Ty.nat σ) (k₀ + k₁ + 3 + widthOf.k + 2) := by
  rw [← widthOf_eq (by have := side_five (N + 3); omega)]
  exact widthOf.cert slow _ _ hT hM hK (width_safe h)

end RangeLIS.Machine
