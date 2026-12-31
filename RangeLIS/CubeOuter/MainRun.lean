module

public import RangeLIS.CubeOuter.Main
public import RangeLIS.CubeOuter.MainReal
public import RangeLIS.Headline.Model

/-!
# A run of the whole algorithm, with its random words; the vocabulary of `RangeLIS/Headline/CubeTime.lean`

Three definitions: `cubePrep` (steps of preprocessing), `cubeRun` (the reported lengths and the steps of a run), `Fine` (what is promised of a
run).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS

variable {γ : Type} {M R : ℕ}

/-- The steps of preprocessing: those of `start`, and one for every random bit, for drawing it. `start` gets the bound `B` for all values, the
initial array, and the table of ranks made from the random words (`DynLIS.Headline.ranks`). -/
def cubePrep (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) : ℕ :=
  w * R + (E.start B (DynLIS.Headline.ranks T M words) a₀).cost

/-- A run of `s` assignments against `policy`: the reported lengths, in order, and the steps of all `s` assignments together. -/
def cubeRun (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) (s : ℕ) :
    List ℕ × ℕ :=
  play E policy (DynLIS.Headline.ranks T M words) s (E.start B (DynLIS.Headline.ranks T M words) a₀).val []

/-- **What is promised of a run of `s` assignments:** every reported length is the length of a longest strictly increasing subsequence of the array
at that time; preprocessing takes at most `prep` steps; and for **every** `s' ≤ s` the first `s'` assignments take together at most `s' · rate`. -/
def Fine (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (prep rate : ℝ) {w : ℕ} (T : ℕ)
    (words : Fin R → Fin (2 ^ w)) : Prop :=
  ¬ DynLIS.Headline.SomeWrong a₀ policy s (cubeRun E B a₀ policy T words s).1 ∧
  (cubePrep E B a₀ T words : ℝ) ≤ prep ∧
  ∀ s' ≤ s, ((cubeRun E B a₀ policy T words s').2 : ℝ) ≤ s' * rate

theorem Fine.mono {E : ChainOps γ M R} {B : ℕ} {a₀ : Arr} {policy : List ℕ → ℕ × ℤ} {s : ℕ} {p p' t t' : ℝ} {w T : ℕ}
    {words : Fin R → Fin (2 ^ w)} (h : Fine E B a₀ policy s p t T words) (hp : p ≤ p') (ht : t ≤ t') : Fine E B a₀ policy s p' t' T words :=
  ⟨h.1, h.2.1.trans hp, fun s' hs => (h.2.2 s' hs).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))⟩

/-! ### Probabilities -/

theorem prob_mono {Ω : Type*} {space : Finset Ω} {p q : Ω → Prop} (h : ∀ ω ∈ space, p ω → q ω) : prob space p ≤ prob space q := by
  classical
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω m => ?_)
  obtain ⟨u, v⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨u, h ω u v⟩

/-- If at most a fraction `1 / m` is outside `p`, then `p` has probability at least `1 − 1 / m`. -/
theorem prob_good {Ω : Type} {space : Finset Ω} {p q : Ω → Prop} {m : ℕ} (hm : 0 < m) (ne : space.Nonempty) (h : ∀ ω ∈ space, ¬ q ω → p ω)
    (few : (event space q).card * m ≤ space.card) : 1 - 1 / (m : ℝ) ≤ prob space p := by
  classical
  have c0 : (0 : ℝ) < space.card := by exact_mod_cast ne.card_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have all : space.card ≤ (space.filter p).card + (event space q).card := by
    refine (Finset.card_le_card fun ω m => ?_).trans (Finset.card_union_le _ _)
    by_cases b : q ω
    · exact Finset.mem_union_right _ (mem_event.mpr ⟨m, b⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m, h ω m b⟩)
  have all' : (space.card : ℝ) ≤ (space.filter p).card + (event space q).card := by exact_mod_cast all
  have few' : ((event space q).card : ℝ) * m ≤ space.card := by exact_mod_cast few
  have few'' : ((event space q).card : ℝ) ≤ space.card / m := (le_div_iff₀ m0).mpr few'
  have e : prob space p = ((space.filter p).card : ℝ) / space.card := by unfold prob; congr!
  rw [e, le_div_iff₀ c0, sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith

/-- An adversary with coins of its own: a probability that is large for every outcome of the coins is large on average. -/
theorem prob_coins {Γ Ω : Type*} {coins : Finset Γ} {space : Finset Ω} (hG : coins.Nonempty) {p : Γ → Ω → Prop} {x : ℝ}
    (h : ∀ g ∈ coins, x ≤ prob space (p g)) : x ≤ prob (coins ×ˢ space) fun z => p z.1 z.2 := by
  classical
  have g0 : (0 : ℝ) < coins.card := by exact_mod_cast hG.card_pos
  have split : (((coins ×ˢ space).filter fun z => p z.1 z.2).card : ℝ) = ∑ g ∈ coins, ((space.filter (p g)).card : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast [Finset.card_filter]
    rfl
  have e : prob (coins ×ˢ space) (fun z => p z.1 z.2) = (∑ g ∈ coins, prob space (p g)) / coins.card := by
    have l : prob (coins ×ˢ space) (fun z => p z.1 z.2) = (((coins ×ˢ space).filter fun z => p z.1 z.2).card : ℝ) / (coins ×ˢ space).card := by
      unfold prob; congr!
    have r (g : Γ) : prob space (p g) = ((space.filter (p g)).card : ℝ) / space.card := by unfold prob; congr!
    rw [l, split, Finset.card_product]
    simp only [r, ← Finset.sum_div]
    rw [div_div, Nat.cast_mul, mul_comm (coins.card : ℝ)]
  rw [e, le_div_iff₀ g0]
  calc x * coins.card = ∑ _g ∈ coins, x := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

/-! ### The final bound for one run -/

/-- `O8.main_fraction` for random words instead of tapes, with real bounds. -/
theorem fine_fraction {State : ℕ → ℕ → ℕ → Type} {O : ∀ T M R, ChainOps (State T M R) M R} {P : Price} {c : ℕ} (hc : 1 ≤ c)
    (good : ∀ T R, 5 ≤ T → ChainGood (O T (T ^ 2) R) P T c) (a e : ℕ) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h2 : 2 ≤ n)
    (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (hB : Within B policy a₀) (hs : s ≤ n ^ a) :
    let T := side (n + 3)
    let R := repetitions (n + 3) (2 * a + 8 + e)
    let C := O8.mainConst P c (2 * a + 8 + e)
    1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ (Fine (O T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ (P.e + 2)))
      (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ (P.e + 2)) (w := Shared.width T (T ^ 2)) T) := by
  classical
  intro T R C
  subst hn
  set n := a₀.length with hn
  have main := O8.main_fraction (O := O) hc good a e policy a₀ s B (hs.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) a)) hB
  simp only [← hn] at main
  set Bad := O8.Bad (O T (T ^ 2) R) (O8.mainPrice P c (2 * a + 8 + e)) policy a₀ s B (n + 3) T with hBad
  have few : (event (Finset.univ : Finset (Fin R → Fin (2 ^ Shared.width T (T ^ 2)))) fun words =>
      Bad (DynLIS.Headline.ranks T (T ^ 2) words)).card * n ^ e ≤ (Finset.univ : Finset (Fin R → Fin (2 ^ Shared.width T (T ^ 2)))).card := by
    have size : (Finset.univ : Finset (Fin R → Fin (2 ^ Shared.width T (T ^ 2)))).card =
        (tapes (Shared.P T (T ^ 2)) (2 ^ Shared.width T (T ^ 2)) R).card := by
      rw [Shared.tight_size]; simp [pow_mul]
    rw [size]
    refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (Nat.le_add_right _ 3) e)) main
    refine Finset.card_le_card_of_injOn (DynLIS.Headline.ranks T (T ^ 2)) ?_ (DynLIS.Headline.ranks_injective T (T ^ 2) R).injOn
    intro words hw
    exact mem_event.mpr ⟨DynLIS.Headline.ranks_mem T (T ^ 2) R words, (mem_event.mp hw).2⟩
  have := prob_good (p := Fine (O T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ (P.e + 2)))
      (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ (P.e + 2)) (w := Shared.width T (T ^ 2)) T)
    (pow_pos (by omega) e) Finset.univ_nonempty (fun words _ ok => ?_) few
  · rwa [Nat.cast_pow] at this
  · rw [hBad, O8.Bad] at ok
    push Not at ok
    obtain ⟨right, cheap, steps⟩ := ok
    exact ⟨DynLIS.Headline.not_wrong_of_truth right, O8.prep_real P c h2 cheap, fun s' h => O8.steps_real P c h2 (steps s' h)⟩

end RangeLIS.Headline
