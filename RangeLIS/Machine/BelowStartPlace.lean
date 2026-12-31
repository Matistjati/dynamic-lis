import RangeLIS.Machine.BlocksClaims
import RangeLIS.BelowHalf.SizeMain
import RangeLIS.Machine.BelowSetting

/-!
# Start of the n^(4/9) structure: where its parts are built

`Place σ env`: what the building of terms, pieces and epochs needs of the word and of the parameters `env` (`FrameDefs.lean`). It does not mention an array, a file or a moment.
`far` is the room: some fixed power of `n + 2` is at most `Far σ` = 2^(half of the word). It is much more than needed.
`words`: the random words are used as they are. `1 + w % ℓ` is computed also for `ℓ = 0` (a term without points), and then it is `1 + w`; and the list is counted.

`Place.std`: the parameters of the program have it, and `views_real` (`BelowSpaceTest.lean`) has it on a real machine.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Scale BlocksSafe

variable {σ : Setting} {env : Env}

structure Place (σ : Setting) (env : Env) : Prop where
  real : ∃ y, σ.fits y = false
  one : 1 ≤ env.n
  large : env.Large
  bins : 2 ≤ env.B ∧ env.B ≤ 2 ^ 10
  scale : 0 < env.S
  pars : env.X ≤ 24 * env.n ∧ env.R ^ 4 ≤ 2 ^ 9 * env.n ∧ env.S ≤ 2 ^ 9 * env.n ∧ env.P ≤ 2 ^ 9 * env.n ∧ env.E ≤ 2 ^ 9 * env.n
  words : (env.ws.length : ℤ) ≤ Far σ ∧ ∀ w ∈ env.ws, (w : ℤ) ≤ Far σ
  far : 2 ^ 1000 * ((env.n : ℤ) + 2) ^ 60 ≤ Far σ

namespace Place

variable (P : Place σ env)
include P

/-- Everything that is a polynomial in `n` fits. -/
theorem near {c : ℤ} {k : ℕ} (hc : c ≤ 2 ^ 1000) (hk : k ≤ 60) : c * ((env.n : ℤ) + 2) ^ k ≤ Far σ := by
  have h : (1 : ℤ) ≤ (env.n : ℤ) + 2 := by omega
  calc c * ((env.n : ℤ) + 2) ^ k ≤ 2 ^ 1000 * ((env.n : ℤ) + 2) ^ k := mul_le_mul_of_nonneg_right hc (pow_nonneg (by omega) _)
    _ ≤ 2 ^ 1000 * ((env.n : ℤ) + 2) ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h hk) (pow_nonneg (by norm_num) _)
    _ ≤ Far σ := P.far

/-- A room, from a bound with a power of `n + 2`. -/
theorem room {B A b a : ℤ} {i j : ℕ} (h1 : 1 ≤ B) (hB : B ≤ b * ((env.n : ℤ) + 2) ^ i) (h2 : 0 ≤ A) (hA : A ≤ a * ((env.n : ℤ) + 2) ^ j) (hc : 2 ^ 20 * (b + 1) ^ 4 * (a + 1) ≤ 2 ^ 1000)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hk : i * 4 + j ≤ 60) : Room σ B A := by
  refine ⟨P.real, h1, h2, le_trans ?_ (P.near hc hk)⟩
  have h : (1 : ℤ) ≤ (env.n : ℤ) + 2 := by omega
  have e1 : (1 : ℤ) ≤ ((env.n : ℤ) + 2) ^ i := one_le_pow₀ h
  have e2 : (1 : ℤ) ≤ ((env.n : ℤ) + 2) ^ j := one_le_pow₀ h
  have f1 : B + 1 ≤ (b + 1) * ((env.n : ℤ) + 2) ^ i := by linarith
  have f2 : A + 1 ≤ (a + 1) * ((env.n : ℤ) + 2) ^ j := by linarith
  calc 2 ^ 20 * (B + 1) ^ 4 * (A + 1) ≤ 2 ^ 20 * ((b + 1) * ((env.n : ℤ) + 2) ^ i) ^ 4 * ((a + 1) * ((env.n : ℤ) + 2) ^ j) := by gcongr
    _ = 2 ^ 20 * (b + 1) ^ 4 * (a + 1) * ((env.n : ℤ) + 2) ^ (i * 4 + j) := by rw [pow_add, pow_mul]; ring

theorem lin : 2 ^ 900 * ((env.n : ℤ) + 2) ≤ Far σ := by
  have h := P.near (c := 2 ^ 900) (k := 1) (by norm_num) (by norm_num)
  rwa [pow_one] at h

/-- Everything linear in `n` fits. -/
theorem small {a : ℕ} (h : a ≤ 2 ^ 100 * (env.n + 2)) : (a : ℤ) ≤ Far σ := by
  have h1 := P.lin
  have h2 : (a : ℤ) ≤ 2 ^ 100 * ((env.n : ℤ) + 2) := by exact_mod_cast h
  have h3 : (2 : ℤ) ^ 100 * ((env.n : ℤ) + 2) ≤ 2 ^ 900 * ((env.n : ℤ) + 2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by omega)
  exact h2.trans (h3.trans h1)

/-- The powers of the side: `T` = `R` ^ 4. -/
theorem side : powT env.R ≤ 2 ^ 9 * env.n ∧ env.R * env.R ≤ 2 ^ 9 * env.n ∧ env.R ≤ 2 ^ 9 * env.n ∧ 0 < env.R := by
  have h := P.pars.2.1
  have r := P.large.wide.R
  have e : powT env.R = env.R ^ 4 := by unfold powT; ring
  have s : env.R ^ 2 ≤ env.R ^ 4 := Nat.pow_le_pow_right r (by norm_num)
  have t : env.R ^ 1 ≤ env.R ^ 4 := Nat.pow_le_pow_right r (by norm_num)
  refine ⟨by omega, by rw [← pow_two]; omega, by rw [pow_one] at t; omega, r⟩

end Place

/-- The parameters of the program. -/
theorem Place.std {n Y : ℕ} {ws : List ℕ} (hr : ∃ y, σ.fits y = false) (hn : 1 ≤ n) (hY : Y ≤ 24 * n) (hw : (ws.length : ℤ) ≤ Far σ ∧ ∀ w ∈ ws, (w : ℤ) ≤ Far σ) (hf : 2 ^ 1000 * ((n : ℤ) + 2) ^ 60 ≤ Far σ) :
    Place σ (Env.std n (Scale.side n) Y ws) := by
  have l := (limits_size 1 0 hn).1
  have two := Scale.two_le_side n
  refine ⟨hr, hn, std_large hn hY ws, ⟨by change 2 ≤ 256; norm_num, by change 256 ≤ 2 ^ 10; norm_num⟩, ?_, ⟨hY, l 4 (by norm_num), l 6 (by norm_num), ?_, l 5 (by norm_num)⟩, hw, hf⟩
  · change 0 < Scale.side n ^ 6; positivity
  · change (Scale.side n ^ 4) ^ 2 ≤ _; rw [← pow_mul]; exact l 8 (by norm_num)

end RangeLIS.Machine.BelowStart
