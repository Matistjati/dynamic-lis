import RangeLIS.PaperText.CCubeText

/-! # Adversaries with random decisions of their own

§"The true history": "An adversary with random decisions of its own is a mixture of deterministic ones, so let the adversary be a function from the lengths
reported so far to the next assignment." -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

/-- **A mixture**: if every fixed adversary `a` has success probability at least `p`, then so has the one that draws `a` with the probabilities `w a`,
independently of the numbers `ω`. -/
theorem mixture {A Ω : Type*} [Fintype A] [Fintype Ω] {E : A → Ω → Prop} {p : ℝ} (w : A → ℝ) (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (h : ∀ a, p ≤ Pr (E a)) : p ≤ ∑ a, w a * Pr (E a) := by
  calc p = ∑ a, w a * p := by rw [← sum_mul, h1, one_mul]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (h0 a)

/-- The same for uniform coins, as one probability over both. -/
theorem Pr_coins {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] {E : Ω₁ → Ω₂ → Prop} {p : ℝ} (h : ∀ a, p ≤ Pr (E a)) :
    p ≤ Pr fun ω : Ω₁ × Ω₂ => E ω.1 ω.2 := by
  classical
  have c1 : (0 : ℝ) < Fintype.card Ω₁ := by exact_mod_cast Fintype.card_pos
  have e : Pr (fun ω : Ω₁ × Ω₂ => E ω.1 ω.2) = (∑ a, Pr (E a)) / Fintype.card Ω₁ := by
    simp only [Pr_eq]
    rw [← Finset.sum_div, div_div, Fintype.card_prod, mul_comm (Fintype.card Ω₁)]
    push_cast
    congr 1
    rw [← Nat.cast_sum]; congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [e, le_div_iff₀ c1]
  calc p * Fintype.card Ω₁ = ∑ _a : Ω₁, p := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun a _ => h a

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- All `t` reports of the run are the lengths of the arrays at their times: the event of `thm_cube_a`. -/
def Cube.Good (c : Par) (A : Arr) (adv : List ℕ → ℕ × ℤ) (t : ℕ) {Q : ℕ} (χ : Rnd c.M Q) : Prop :=
  let r := (c.run (textOps c.S c.M c.Y Q) (fun q => (χ q : ℕ)) A adv t).2
  r.length = t ∧ ∀ i < t, r[i]? = some (lisArr c.n (arrAt A adv r (i+1)))

/-- `thm_cube_a` for an adversary with coins: it draws `g` from a finite set, uniformly and independently of the random numbers of the structure, and then
plays `adv g`. The probability is over both. -/
theorem thm_cube_a_coins {B : ℝ} (hB : 1 ≤ B) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ A, Small n U A → ∀ (G : Type) [Fintype G] [Nonempty G] (adv : G → List ℕ → ℕ × ℤ), (∀ g, IsAdv n U (adv g)) → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ Pr fun ω : G × Rnd (cubePar n U).M Q => Good (cubePar n U) A (adv ω.1) t ω.2 := by
  obtain ⟨K, hK⟩ := thm_cube_a hB
  refine ⟨K, fun n U hn => ?_⟩
  obtain ⟨Q, h1, h2⟩ := hK n U hn
  refine ⟨Q, h1, fun A hA G _ _ adv hadv t ht => ?_⟩
  exact Pr_coins (E := fun (g : G) (χ : Rnd (cubePar n U).M Q) => Good (cubePar n U) A (adv g) t χ) fun g => h2 A hA (adv g) (hadv g) t ht

end RangeLIS.PaperText
