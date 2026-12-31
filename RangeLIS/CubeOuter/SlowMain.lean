module

public import RangeLIS.CubeOuter.SlowRun
public import RangeLIS.CubeOuter.MainPaper

/-!
# From the contract with a bound for every assignment to the final theorem

As `Main.lean`, `MainRun.lean` and `MainPaper.lean`, for `ChainWorst` in place of `ChainGood`. Two definitions belong to the statement of
`RangeLIS/Headline/CubeWorst.lean`: `cubeCosts`, the steps of each assignment of a run, and `FineEach`, what is promised of a run.
`FineEach.fine`: this promise contains that of `CubeTime` (`Fine`), with the same bounds. `mainConst_le`: the constant in numbers.

The contract alone says nothing about a real algorithm (`brute_good` in `Tests/CubeTime.lean`: brute force that claims to cost 0); the final theorem
is the instance for the program `cubeSlow`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Slow

open DirectLIS

/-- The bad event for a run of `s` assignments and the price `Q`. -/
def Bad {γ : Type} {M R : ℕ} (E : ChainOps γ M R) (Q : Price) (adv : Adversary) (a₀ : Arr) (s B n t : ℕ) (ω : Tape (Shared.Scale M) R) : Prop :=
  (play E adv ω s (E.start B ω a₀).val []).1 ≠ truth adv a₀ [] s ∨ Q.unit (n + B) 0 * n < (E.start B ω a₀).cost ∨
    ∃ x ∈ costs E adv ω s (E.start B ω a₀).val [], Q.unit (n + B) 0 * (1 * t) < x

/-- At most a fraction `n^(−e)` of the tapes is bad. -/
theorem main_fraction {γ : ℕ → ℕ → ℕ → Type} {O : ∀ T M R, ChainOps (γ T M R) M R} {P : Price} {c : ℕ} (hc : 1 ≤ c)
    (good : ∀ T R, 5 ≤ T → ChainWorst (O T (T ^ 2) R) P T c) (a e : ℕ) (adv : Adversary) (a₀ : Arr) (s B : ℕ) (hs : s ≤ (a₀.length + 3) ^ a)
    (hB : Within B adv a₀) :
    let n := a₀.length + 3; let t := side n; let R := repetitions n (2 * a + 8 + e)
    let Ω := tapes (Shared.P t (t ^ 2)) (2 ^ Shared.width t (t ^ 2)) R
    (event Ω (Bad (O t (t ^ 2) R) (O8.mainPrice P c (2 * a + 8 + e)) adv a₀ s B n t)).card * n ^ e ≤ Ω.card := by
  intro n t R Ω
  have five : 5 ≤ t := O8.side_five n
  have three : 3 ≤ n := Nat.le_add_left _ _
  have len : a₀.length ≤ n := Nat.le_add_right _ _
  have size : a₀.length + t ^ 2 + B + 3 = n + t ^ 2 + B := by unfold n; omega
  refine le_trans (Nat.mul_le_mul_right _ (dominated Ω fun ω _ bad ok => ?_))
    (Fixed.historical adv a₀ (by omega) (Nat.le_self_pow (by decide) t) hc hs e)
  have run := good t R five adv a₀ s B ω five (Nat.le_self_pow (by decide) t) hc hB ok
  simp only [size] at run
  rcases bad with wrong | dear | ⟨x, m, dear⟩
  · exact wrong run.2.1
  · exact absurd (run.1.trans (O8.prep_le P c three len (by omega))) (not_le.mpr dear)
  · have h := O8.steps_le (B := B) P c (q := 2 * a + 8 + e) three len (by omega) 1
    rw [Nat.one_mul] at h
    exact absurd ((run.2.2 x m).trans h) (not_le.mpr dear)

end DynLIS.CubeOuter.Slow

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS

variable {γ : Type} {M R : ℕ}

/-- The steps of each of the `s` assignments of the run `cubeRun E B a₀ policy T words s`, in order. -/
def cubeCosts (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) (s : ℕ) : List ℕ :=
  costs E policy (DynLIS.Headline.ranks T M words) s (E.start B (DynLIS.Headline.ranks T M words) a₀).val []

/-- **What is promised of a run of `s` assignments:** every reported length is the length of a longest strictly increasing subsequence of the array
at that time; preprocessing takes at most `prep` steps; and **every single one** of the assignments takes at most `rate` steps. -/
def FineEach (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (prep rate : ℝ) {w : ℕ} (T : ℕ)
    (words : Fin R → Fin (2 ^ w)) : Prop :=
  ¬ DynLIS.Headline.SomeWrong a₀ policy s (cubeRun E B a₀ policy T words s).1 ∧
  (cubePrep E B a₀ T words : ℝ) ≤ prep ∧
  ∀ t ∈ cubeCosts E B a₀ policy T words s, (t : ℝ) ≤ rate

theorem FineEach.mono {E : ChainOps γ M R} {B : ℕ} {a₀ : Arr} {policy : List ℕ → ℕ × ℤ} {s : ℕ} {p p' t t' : ℝ} {w T : ℕ}
    {words : Fin R → Fin (2 ^ w)} (h : FineEach E B a₀ policy s p t T words) (hp : p ≤ p') (ht : t ≤ t') :
    FineEach E B a₀ policy s p' t' T words :=
  ⟨h.1, h.2.1.trans hp, fun x m => (h.2.2 x m).trans ht⟩

/-- `Slow.main_fraction` for random words instead of tapes, with real bounds. -/
theorem fineEach_fraction {State : ℕ → ℕ → ℕ → Type} {O : ∀ T M R, ChainOps (State T M R) M R} {P : Price} {c : ℕ} (hc : 1 ≤ c)
    (good : ∀ T R, 5 ≤ T → ChainWorst (O T (T ^ 2) R) P T c) (a e : ℕ) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h2 : 2 ≤ n)
    (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (hB : Within B policy a₀) (hs : s ≤ n ^ a) :
    let T := side (n + 3)
    let R := repetitions (n + 3) (2 * a + 8 + e)
    let C := O8.mainConst P c (2 * a + 8 + e)
    1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ (FineEach (O T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ (P.e + 2)))
      (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ (P.e + 2)) (w := Shared.width T (T ^ 2)) T) := by
  classical
  intro T R C
  subst hn
  set n := a₀.length with hn
  have main := Slow.main_fraction (O := O) hc good a e policy a₀ s B (hs.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) a)) hB
  simp only [← hn] at main
  set Bad := Slow.Bad (O T (T ^ 2) R) (O8.mainPrice P c (2 * a + 8 + e)) policy a₀ s B (n + 3) T with hBad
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
  have := prob_good (p := FineEach (O T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ (P.e + 2)))
      (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ (P.e + 2)) (w := Shared.width T (T ^ 2)) T)
    (pow_pos (by omega) e) Finset.univ_nonempty (fun words _ ok => ?_) few
  · rwa [Nat.cast_pow] at this
  · rw [hBad, Slow.Bad] at ok
    push Not at ok
    obtain ⟨right, cheap, steps⟩ := ok
    refine ⟨DynLIS.Headline.not_wrong_of_truth right, O8.prep_real P c h2 cheap, fun x m => ?_⟩
    have := O8.steps_real P c h2 (steps x m)
    rwa [Nat.cast_one, one_mul] at this

/-- **The constant of the final theorem in numbers**, for `c = 1`: at most `D q²`, where `q = 2a + 8 + e`. -/
theorem mainConst_le (P : Price) {D : ℕ} (h : 5 * (576 + 56628 * P.c * 6 ^ P.e) * 30 ^ (P.e + 2) ≤ D) {q : ℕ} (hq : 1 ≤ q) :
    O8.mainConst P 1 q ≤ (D : ℝ) * (q : ℝ) ^ 2 := by
  have h1 : 576 * q + (O8.mainPrice P 1 q).c ≤ (576 + 56628 * P.c * 6 ^ P.e) * q ^ 2 := by
    have : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
    unfold O8.mainPrice
    calc 576 * q + 26 * (P.c * 6 ^ P.e * (33 * q) ^ 2 * (1 + 1)) ≤ 576 * q ^ 2 + 26 * (P.c * 6 ^ P.e * (33 * q) ^ 2 * (1 + 1)) := by omega
      _ = _ := by ring
  have h2 : 5 * (576 * q + (O8.mainPrice P 1 q).c) * 30 ^ (P.e + 2) ≤ D * q ^ 2 :=
    calc 5 * (576 * q + (O8.mainPrice P 1 q).c) * 30 ^ (P.e + 2) ≤ 5 * ((576 + 56628 * P.c * 6 ^ P.e) * q ^ 2) * 30 ^ (P.e + 2) := by gcongr
      _ = 5 * (576 + 56628 * P.c * 6 ^ P.e) * 30 ^ (P.e + 2) * q ^ 2 := by ring
      _ ≤ D * q ^ 2 := Nat.mul_le_mul_right _ h
  unfold O8.mainConst
  exact_mod_cast h2

/-- The same for the price of `cube_worst` in `SlowFinal.lean`; the kernel compares two numbers. -/
theorem cube_const {q : ℕ} (hq : 1 ≤ q) : O8.mainConst ⟨26 * 2 ^ 299 + 344, 44⟩ 1 q ≤ 2 ^ 662 * (q : ℝ) ^ 2 := by
  have h := mainConst_le ⟨26 * 2 ^ 299 + 344, 44⟩ (D := 2 ^ 662) (by decide +kernel) hq
  rwa [Nat.cast_pow] at h

/-- The final theorem, from the contract `ChainWorst` of the structure. `C (2a + 8 + e)` is the constant. -/
theorem cubeWorst_of {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) {P : Price} {c k : ℕ} (hk : P.e + 2 = k)
    (hc : 1 ≤ c) (good : ∀ T R, 5 ≤ T → ChainWorst (O T (T ^ 2) R) P T c) (C : ℕ → ℝ) (hC : ∀ q, 1 ≤ q → O8.mainConst P c q ≤ C q) :
    (∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C := C (2 * a + 8 + e)
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineEach (O T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ k)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineEach (O T (T ^ 2) R) (n ^ b) a₀ policy s (K * (n : ℝ) ^ (1 + ε)) (K * (n : ℝ) ^ (1 / 3 + ε)) T words) := by
  have within {a₀ : Arr} {B : ℕ} {policy : List ℕ → ℕ × ℤ} (h : ∀ y, some y ∈ a₀ → |y| ≤ B) (h' : ∀ seen, |(policy seen).2| ≤ B) :
      Within B policy a₀ := ⟨fun y m => h y (by simpa [DynLIS.vals] using m), h'⟩
  subst hk
  refine ⟨fun a e a₀ n hn h2 => ?_, fun a e b ε hε => ?_⟩
  · intro C' T R w
    have le : O8.mainConst P c (2 * a + 8 + e) ≤ C' := hC _ (by omega)
    refine ⟨(O8.bits_real P c h2 _).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _)), fun B policy s h h' hs => ?_⟩
    have l0 : 0 ≤ Real.log (n + B) ^ (P.e + 2) := pow_nonneg (Real.log_nonneg (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have := Nat.cast_nonneg (α := ℝ) B
      linarith)) _
    refine (fineEach_fraction hc good a e a₀ hn h2 B policy s (within h h') hs).trans (prob_mono fun words _ ok => ok.mono ?_ ?_)
    · gcongr
    · gcongr
  · obtain ⟨K, K0, rate⟩ := O8.log_rate (P.e + 2) b hε
    refine ⟨O8.mainConst P c (2 * a + 8 + e) * K, ?_⟩
    intro a₀ n hn h2 T R w policy s h h' hs
    have C0 := O8.mainConst_nonneg P c (2 * a + 8 + e)
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have l := rate n h2
    refine (fineEach_fraction hc good a e a₀ hn h2 (n ^ b) policy s (within (by exact_mod_cast h) (by exact_mod_cast h')) hs).trans
      (prob_mono fun words _ ok => ok.mono ?_ ?_)
    · calc _ ≤ (n : ℝ) * (O8.mainConst P c (2 * a + 8 + e) * (K * (n : ℝ) ^ ε)) := by gcongr
        _ = _ := by rw [Real.rpow_add n0, Real.rpow_one]; ring
    · calc _ ≤ O8.mainConst P c (2 * a + 8 + e) * (n : ℝ) ^ (1 / 3 : ℝ) * (K * (n : ℝ) ^ ε) := by gcongr
        _ = _ := by rw [Real.rpow_add n0]; ring

/-- The first half for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the random words, and then
plays `policy g`. The probability is over both. -/
theorem cubeWorst_coins_of {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) {P : Price} {c k : ℕ} (hk : P.e + 2 = k)
    (hc : 1 ≤ c) (good : ∀ T R, 5 ≤ T → ChainWorst (O T (T ^ 2) R) P T c) (C : ℕ → ℝ) (hC : ∀ q, 1 ≤ q → O8.mainConst P c q ≤ C q) :
    ∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C := C (2 * a + 8 + e)
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          FineEach (O T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ k))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) T z.2 := by
  intro a e a₀ n hn h2 C' T R w Γ coins ne B policy s hB hB' hs
  have one (g : Γ) := ((cubeWorst_of O hk hc good C hC).1 a e a₀ n hn h2).2 B (policy g) s hB (hB' g) hs
  exact prob_coins (p := fun g (words : Fin R → Fin (2 ^ w)) => FineEach (O T (T ^ 2) R) B a₀ (policy g) s
    (n * (C' * Real.log (n + B) ^ k)) (C' * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) T words) ne fun g _ => one g

end RangeLIS.Headline
