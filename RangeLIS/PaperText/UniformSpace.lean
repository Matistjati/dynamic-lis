import RangeLIS.PaperText.UniformSpaceRun
import RangeLIS.PaperText.DSpace

/-!
# `thm:space`: the numbers are computed

`thm_space` gives the program `cubeSpace T M R` the numbers `T` (the text's `S`), `M = T²`, `R` (the text's `Q`), and the random words have `w` bits. Here `spaceN` computes them from `n` and one natural number `q`, which depends on `B` only, with counted steps, and with them the limit for the walk and the powers of two that reduce the
random words; its steps are added to preprocessing and to the memory.

| text | Lean |
|---|---|
| the parameters, and the program that reads them | `UniformSpaceRun.lean`: `spaceN`, `spaceK`, `tapeK` |
| `thm:space` | `thm_space_uniform` |
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace RangeLIS.PaperText

open RangeLIS.Headline DynLIS.CubeOuter DynLIS.Headline DirectLIS Cube.Uniform Steps

-- Without this Lean unfolds the numbers.
attribute [local irreducible] Shared.width side repetitions O6.fuelOf spaceN

/-- `thm_space` with `c` steps more in preprocessing, for the program `cubeSpace`. -/
theorem space_old {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 2 ≤ n) {c : ℕ} (hc : c ≤ 40 * n + 500) : let q := 2 * ⌈B⌉₊ + 8 + ⌈B⌉₊; let K : ℝ := 2 ^ 671 * (q : ℝ) ^ 2 + 290 * 2 ^ 46; let T := side (n + 3); let M := T ^ 2; let R := repetitions (n + 3) q; let w := Shared.width T M
    ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    w = Shared.width T M ∧
    ∀ U : ℕ, 1 ≤ U → ∀ a₀ : DynLIS.Arr, a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ U) →
    ∀ policy : List ℕ → ℕ × ℤ, (∀ seen, |(policy seen).2| ≤ U) →
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ Shared.width T M) =>
        (∀ k < t, (cubeRun (cubeSpace T M R) U a₀ policy T words t).1[k]? =
          some (lis (vals (DynLIS.applyOps a₀
            (played policy (cubeRun (cubeSpace T M R) U a₀ policy T words t).1 (k + 1)))))) ∧
        ((c + cubePrep (cubeSpace T M R) U a₀ T words : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
        (∀ x ∈ cubeCosts (cubeSpace T M R) U a₀ policy T words t,
          (x : ℝ) ≤ K * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + U) ^ 46)) ∧
        ∀ s ≤ t, ((c + cubeMemory (cubeSpace T M R) U a₀ policy T words s : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
          Space.Recent (cubeSlow T M R) (cubeSpace T M R) policy (ranks T M words) U a₀ s := by
  dsimp only
  obtain ⟨hbits, -⟩ := CubeSpace.1 ⌈B⌉₊ ⌈B⌉₊ (List.replicate n none) n (List.length_replicate ..) hn
  have k0 : (0 : ℝ) ≤ 290 * 2 ^ 46 := by positivity
  refine ⟨hbits.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right k0) (sq_nonneg _)), rfl, fun U _ a₀ hlen hval policy hpol t ht => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht' : t ≤ n ^ ⌈B⌉₊ := by
    have h1 : (t : ℝ) ≤ (n : ℝ) ^ (⌈B⌉₊ : ℝ) := ht.trans (Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil B))
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have main := (CubeSpace.1 ⌈B⌉₊ ⌈B⌉₊ a₀ n hlen hn).2 U policy t hval hpol ht'
  have hp : 1 - (n : ℝ) ^ (-B) ≤ 1 - 1 / (n : ℝ) ^ ⌈B⌉₊ := by
    rw [Real.rpow_neg hn0.le, one_div]
    have h1 : (n : ℝ) ^ B ≤ (n : ℝ) ^ ⌈B⌉₊ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil B)
    have := inv_anti₀ (Real.rpow_pos_of_pos hn0 B) h1
    linarith
  -- the steps of `spaceN`
  have L1 : 1 ≤ 2 * Real.log ((n : ℝ) + U) := by
    have := Real.log_two_gt_d9
    have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ n + U by linarith)
    linarith
  have L46 : (1 : ℝ) ≤ 2 ^ 46 * Real.log ((n : ℝ) + U) ^ 46 := by rw [← mul_pow]; exact one_le_pow₀ L1
  have L0 : 0 ≤ Real.log ((n : ℝ) + U) ^ 46 := pow_nonneg (by linarith) _
  have c1 : (c : ℝ) ≤ 290 * 2 ^ 46 * (n * Real.log ((n : ℝ) + U) ^ 46) := by
    have h1 : (c : ℝ) ≤ 40 * n + 500 := by exact_mod_cast hc
    calc _ ≤ 290 * (n : ℝ) * 1 := by linarith
      _ ≤ 290 * (n : ℝ) * (2 ^ 46 * Real.log ((n : ℝ) + U) ^ 46) := mul_le_mul_of_nonneg_left L46 (by positivity)
      _ = _ := by ring
  generalize (2 : ℝ) ^ 671 * ((2 * ⌈B⌉₊ + 8 + ⌈B⌉₊ : ℕ) : ℝ) ^ 2 = K₁ at *
  refine hp.trans (main.trans (prob_mono fun words _ h => ?_))
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨fun k hk => ?_, ?_, fun x hx => ?_, fun s hs => ⟨?_, (h4 s hs).2⟩⟩
  · by_contra hne
    exact h1 ⟨k, hk, hne⟩
  · rw [Nat.cast_add]
    exact (add_le_add c1 (h2.trans (le_of_eq (mul_left_comm _ _ _)))).trans_eq (by ring)
  · refine ((h3 x hx).trans (le_of_eq (mul_assoc _ _ _))).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right k0) (by positivity))
  · rw [Nat.cast_add]
    exact (add_le_add c1 ((h4 s hs).1.trans (le_of_eq (mul_left_comm _ _ _)))).trans_eq (by ring)

/-- The statement of `thm_space_uniform` for the right numbers `k`, if they cost `c` steps. -/
theorem space_at {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 2 ≤ n) {k : SpaceNums} (hk : k = stdK (2 * ⌈B⌉₊ + 8 + ⌈B⌉₊) n) {c : ℕ} (hc : c ≤ 40 * n + 500) : let K : ℝ := 2 ^ 671 * ((2 * ⌈B⌉₊ + 8 + ⌈B⌉₊ : ℕ) : ℝ) ^ 2 + 290 * 2 ^ 46
    ((k.w * k.R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    k.w = Shared.width k.T (k.T ^ 2) ∧
    ∀ U : ℕ, 1 ≤ U → ∀ a₀ : DynLIS.Arr, a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ U) →
    ∀ policy : List ℕ → ℕ × ℤ, (∀ seen, |(policy seen).2| ≤ U) →
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ prob Finset.univ fun words : Fin k.R → Fin (2 ^ k.w) =>
        let run := runK k words U a₀ policy t
        (∀ i < t, run.1[i]? = some (lis (vals (DynLIS.applyOps a₀ (played policy run.1 (i + 1)))))) ∧
        ((c + prepK k words U a₀ : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
        (∀ x ∈ costsK k words U a₀ policy t, (x : ℝ) ≤ K * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + U) ^ 46)) ∧
        ∀ s ≤ t, ((c + memK k words U a₀ policy s : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
          Space.Recent (cubeSlow k.T (k.T ^ 2) k.R) (spaceK k) policy (tapeK k words) U a₀ s := by
  have f : k.Fits := hk ▸ stdK_fits _ n
  have e1 : k.T = side (n + 3) := by rw [hk]; rfl
  have e2 : k.R = repetitions (n + 3) (2 * ⌈B⌉₊ + 8 + ⌈B⌉₊) := by rw [hk]; rfl
  have e3 : k.w = Shared.width (side (n + 3)) (side (n + 3) ^ 2) := by rw [hk]; rfl
  clear hk
  dsimp only
  simp only [spaceK_eq f, tapeK_eq f, runs_eq f, prep_eq f]
  have h := space_old hB hn hc
  dsimp only at h
  rw [← e1, ← e2] at h
  rw [← e1] at e3
  obtain ⟨T, R, w, g, p⟩ := k
  dsimp only at e1 e2 e3 h ⊢
  clear f
  subst e3
  exact h

/-- **`thm:space` for one program that computes its numbers.** The statement is that of `thm_space` (what it says, and the differences to the text, are listed there), with its `C = 46`, for the program `spaceK`, `tapeK` with the numbers `k` that `spaceN q n` computes: `T`, `R`, the bits `w` of a random word, the limit for the walk, and the
powers of two that reduce the random words. **The program gets** `n`, `U`, the array, the random words, and one natural number `q`, which depends on `B` only.

**The program is `spaceN q n`, and then the structure `spaceK k`, whose operations read `k`.** It is put together here, in the statement, not in one `def`: `runK`, `prepK`, `costsK`, `memK` are the run of `spaceK k`, and the steps of `spaceN` are added to preprocessing and to the memory. (`spaceFamU` in `UniformGrowSpace.lean` is the same
program as one `def`, for lists.) `runs_eq` says that `spaceK k` does what `cubeSpace` does. -/
theorem thm_space_uniform : ∀ B : ℝ, 1 ≤ B → ∃ (q : ℕ) (K : ℝ), ∀ n : ℕ, 2 ≤ n → let k := (spaceN q n).val
    ((k.w * k.R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    k.w = Shared.width k.T (k.T ^ 2) ∧
    ∀ U : ℕ, 1 ≤ U → ∀ a₀ : DynLIS.Arr, a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ U) →
    ∀ policy : List ℕ → ℕ × ℤ, (∀ seen, |(policy seen).2| ≤ U) →
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ prob Finset.univ fun words : Fin k.R → Fin (2 ^ k.w) =>
        let run := runK k words U a₀ policy t
        (∀ i < t, run.1[i]? = some (lis (vals (DynLIS.applyOps a₀ (played policy run.1 (i + 1)))))) ∧
        (((spaceN q n).cost + prepK k words U a₀ : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
        (∀ x ∈ costsK k words U a₀ policy t, (x : ℝ) ≤ K * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + U) ^ 46)) ∧
        ∀ s ≤ t, (((spaceN q n).cost + memK k words U a₀ policy s : ℕ) : ℝ) ≤ K * (n * Real.log (n + U) ^ 46) ∧
          Space.Recent (cubeSlow k.T (k.T ^ 2) k.R) (spaceK k) policy (tapeK k words) U a₀ s := by
  refine fun B hB => ⟨2 * ⌈B⌉₊ + 8 + ⌈B⌉₊, 2 ^ 671 * ((2 * ⌈B⌉₊ + 8 + ⌈B⌉₊ : ℕ) : ℝ) ^ 2 + 290 * 2 ^ 46, fun n hn => ?_⟩
  obtain ⟨hv, hc, -⟩ := spaceN_spec (2 * ⌈B⌉₊ + 8 + ⌈B⌉₊) n
  exact space_at hB hn hv hc

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_space_uniform
