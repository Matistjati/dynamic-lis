module

public import RangeLIS.CubeOuter.MainRun

/-!
# From the contract of the chain to the final theorem

For every structure `O` that satisfies `ChainGood` (`RangeLIS/CubeOuter/Blocks.lean`): the probability, the choice of the parameters, and the arithmetic.
`k` is the power of the logarithm in the price of the contract plus 2; for a given price it is a number.
The contract alone says nothing about a real algorithm: a structure that recomputes the answer and claims that this costs nothing satisfies it too
(`Tests/CubeTime.lean`). The final theorem, `RangeLIS.Headline.CubeTime`, is the instance for the program `cubeOps`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS

/-- The final theorem, from the contract `ChainGood` of the structure. -/
theorem cubeTime_of {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) {P : Price} {c k : ℕ} (hk : P.e + 2 = k)
    (hc : 1 ≤ c) (good : ∀ T R, 5 ≤ T → ChainGood (O T (T ^ 2) R) P T c) :
    (∀ a e : ℕ, ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          Fine (O T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ k)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          Fine (O T (T ^ 2) R) (n ^ b) a₀ policy s (K * (n : ℝ) ^ (1 + ε)) (K * (n : ℝ) ^ (1 / 3 + ε)) T words) := by
  have within {a₀ : Arr} {B : ℕ} {policy : List ℕ → ℕ × ℤ} (h : ∀ y, some y ∈ a₀ → |y| ≤ B) (h' : ∀ seen, |(policy seen).2| ≤ B) :
      Within B policy a₀ := ⟨fun y m => h y (by simpa [DynLIS.vals] using m), h'⟩
  subst hk
  refine ⟨fun a e => ⟨O8.mainConst P c (2 * a + 8 + e), ?_⟩, fun a e b ε hε => ?_⟩
  · intro a₀ n hn h2 T R w
    exact ⟨O8.bits_real P c h2 _, fun B policy s h h' hs => fine_fraction hc good a e a₀ hn h2 B policy s (within h h') hs⟩
  · obtain ⟨K, K0, rate⟩ := O8.log_rate (P.e + 2) b hε
    refine ⟨O8.mainConst P c (2 * a + 8 + e) * K, ?_⟩
    intro a₀ n hn h2 T R w policy s h h' hs
    have C0 := O8.mainConst_nonneg P c (2 * a + 8 + e)
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have l := rate n h2
    refine (fine_fraction hc good a e a₀ hn h2 (n ^ b) policy s (within (by exact_mod_cast h) (by exact_mod_cast h')) hs).trans
      (prob_mono fun words _ ok => ok.mono ?_ ?_)
    · calc _ ≤ (n : ℝ) * (O8.mainConst P c (2 * a + 8 + e) * (K * (n : ℝ) ^ ε)) := by gcongr
        _ = _ := by rw [Real.rpow_add n0, Real.rpow_one]; ring
    · calc _ ≤ O8.mainConst P c (2 * a + 8 + e) * (n : ℝ) ^ (1 / 3 : ℝ) * (K * (n : ℝ) ^ ε) := by gcongr
        _ = _ := by rw [Real.rpow_add n0]; ring

/-- The first half of the final theorem for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the
random words, and then plays `policy g`. The probability is over both. -/
theorem cubeTime_coins_of {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) {P : Price} {c k : ℕ} (hk : P.e + 2 = k)
    (hc : 1 ≤ c) (good : ∀ T R, 5 ≤ T → ChainGood (O T (T ^ 2) R) P T c) :
    ∀ a e : ℕ, ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          Fine (O T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ k))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) T z.2 := by
  intro a e
  obtain ⟨C, h⟩ := (cubeTime_of O hk hc good).1 a e
  refine ⟨C, ?_⟩
  intro a₀ n hn h2 T R w Γ coins ne B policy s hB hB' hs
  have one (g : Γ) := (h a₀ n hn h2).2 B (policy g) s hB (hB' g) hs
  exact prob_coins (p := fun g (words : Fin R → Fin (2 ^ w)) => Fine (O T (T ^ 2) R) B a₀ (policy g) s
    (n * (C * Real.log (n + B) ^ k)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) T words) ne fun g _ => one g

end RangeLIS.Headline
