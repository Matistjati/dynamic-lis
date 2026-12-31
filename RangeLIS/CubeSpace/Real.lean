module

public import RangeLIS.CubeSpace.Memory

/-!
# From the contract of a chain to the final theorem with memory

For every `O` with `ChainWorst (O T (T²) R) P T c` and `ChainStart (O T (T²) R) Q T c`, with prices `P` and `Q` for all `T` and `R`: the theorem for
`spaceOps (O T (T²) R) Q c`, where `Q` is the price of the budget, and its power of the logarithm is not smaller than that of `P`.
`prob_supports`: whatever holds on every tape that supports the history of the run has probability at least `1 − n^(−e)`. It is the count
`Fixed.historical`, as in `fineEach_fraction`, for any property; the event is the same. `fine_words`: on such a tape the run is as `FineSpace` says.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS DynLIS.CubeOuter.Space

/-- **The event.** With the parameters of the final theorem, random words support the history of the whole
run with probability at least `1 − n^(−e)`. -/
theorem prob_supports {c : ℕ} (hc : 1 ≤ c) (a e : ℕ) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h2 : 2 ≤ n) (policy : List ℕ → ℕ × ℤ) (s : ℕ)
    (hs : s ≤ n ^ a) {T R : ℕ} (hT : T = side (n + 3)) (hR : R = repetitions (n + 3) (2 * a + 8 + e))
    {p : (Fin R → Fin (2 ^ Shared.width T (T ^ 2))) → Prop}
    (h : ∀ words, Fixed.Supports T c n (Fixed.history policy a₀ [] s) (DynLIS.Headline.ranks T (T ^ 2) words) → p words) :
    1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ p := by
  classical
  have five : 5 ≤ T := hT ▸ O8.side_five _
  subst hn
  have main := Fixed.historical (c := c) policy a₀ (T := T) (M := T ^ 2) (by omega) (Nat.le_self_pow (by decide) T) hc
    (hs.trans (Nat.pow_le_pow_left (Nat.le_add_right _ 3) a)) e
  dsimp only at main
  rw [← hR] at main
  generalize a₀.length = n at *
  have few : (event (Finset.univ : Finset (Fin R → Fin (2 ^ Shared.width T (T ^ 2)))) fun words =>
      ¬ Fixed.Supports T c n (Fixed.history policy a₀ [] s) (DynLIS.Headline.ranks T (T ^ 2) words)).card * n ^ e ≤
      (Finset.univ : Finset (Fin R → Fin (2 ^ Shared.width T (T ^ 2)))).card := by
    have size : (Finset.univ : Finset (Fin R → Fin (2 ^ Shared.width T (T ^ 2)))).card =
        (tapes (Shared.P T (T ^ 2)) (2 ^ Shared.width T (T ^ 2)) R).card := by
      rw [Shared.tight_size]; simp [pow_mul]
    rw [size]
    refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (Nat.le_add_right _ 3) e)) main
    refine Finset.card_le_card_of_injOn (DynLIS.Headline.ranks T (T ^ 2)) ?_ (DynLIS.Headline.ranks_injective T (T ^ 2) R).injOn
    intro words hw
    exact mem_event.mpr ⟨DynLIS.Headline.ranks_mem T (T ^ 2) R words, (mem_event.mp hw).2⟩
  have := prob_good (p := p) (pow_pos (by omega) e) Finset.univ_nonempty (fun words _ ok => h words (not_not.1 ok)) few
  rwa [Nat.cast_pow] at this

variable {γ : Type} {P Q : Price} {c : ℕ}

/-- **One run**, on a tape that supports its history, with real bounds: `L = C log^k (n + B)`. -/
theorem fine_words {n q : ℕ} (h2 : 2 ≤ n) (hq : 1 ≤ q) {T R : ℕ} (hT : T = side (n + 3)) (hR : R = repetitions (n + 3) q)
    {O : ChainOps γ (T ^ 2) R} (good : ChainWorst O P T c) (first : ChainStart O Q T c) (hP : P.e ≤ Q.e) (hQ : 1 ≤ Q.e) (hc : 1 ≤ c)
    {a₀ : Arr} (hn : a₀.length = n) {B s : ℕ} {policy : List ℕ → ℕ × ℤ} (hB : Within B policy a₀) {words : Fin R → Fin (2 ^ Shared.width T (T ^ 2))}
    (ok : Fixed.Supports T c n (Fixed.history policy a₀ [] s) (DynLIS.Headline.ranks T (T ^ 2) words)) :
    let L := O8.mainConst (spacePrice P Q) c q * Real.log (n + B) ^ (Q.e + 2)
    FineSpace O (spaceOps O Q c) B a₀ policy s (n * L) ((n : ℝ) ^ (1 / 3 : ℝ) * L) (151 * (n * L)) T words := by
  intro L
  have hq' : repetitions (n + 3) q = R := hR.symm
  have ht' : side (n + 3) = T := hT.symm
  set V := spacePrice P Q
  set ω := DynLIS.Headline.ranks T (T ^ 2) words
  have five : 5 ≤ T := hT ▸ O8.side_five _
  have tm : T ≤ T ^ 2 := Nat.le_self_pow (by decide) T
  have run := spaceWorst good first hP hQ policy a₀ s B ω five tm hc hB (by rw [hn]; exact ok)
  have len : n ≤ n + 3 := by omega
  have size : n + T ^ 2 + B + 3 = n + 3 + T ^ 2 + B := by omega
  simp only [hn, size] at run
  have prepS := O8.prep_le (B := B) V c (show 3 ≤ n + 3 by omega) len hq
  have stepsS := O8.steps_le (B := B) V c (show 3 ≤ n + 3 by omega) len hq
  have prepR := fun {x : ℕ} => O8.prep_real (B := B) V c h2 (q := q) (x := x)
  have stepsR := fun {s x : ℕ} => O8.steps_real (B := B) V c h2 (q := q) (s := s) (x := x)
  rw [ht', hq'] at prepS prepR
  rw [ht', hq'] at stepsS
  rw [ht'] at stepsR
  have he : V.e = Q.e := rfl
  simp only [he] at prepR stepsR
  obtain ⟨r1, r2, r3⟩ := run
  have prep : (cubePrep (spaceOps O Q c) B a₀ T words : ℝ) ≤ n * L := prepR (r1.trans prepS)
  have each : ∀ t ∈ cubeCosts (spaceOps O Q c) B a₀ policy T words s, (t : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * L := fun t m => by
    have h := stepsS 1
    rw [Nat.one_mul] at h
    have := stepsR ((r3 t m).trans h)
    rw [Nat.cast_one, one_mul] at this
    exact this.trans_eq (by ring)
  refine ⟨⟨DynLIS.Headline.not_wrong_of_truth r2, prep, each⟩, fun s' hs => ?_⟩
  -- the memory
  have S : Base O P Q T c n B ω (Fixed.history policy a₀ [] s') :=
    ⟨good, first, five, tm, hc, O8.supports_mono (O8.history_mono policy hs a₀ []) ok⟩
  have h₀ : Fits n B a₀ := ⟨hn, hB.1⟩
  have ha := Fixed.head_history policy a₀ [] s'
  refine ⟨?_, recent_ok S h₀ hB.2 fun _ m => m⟩
  have led := ledger_ok S h₀ hB.2 s' [] _ [] ⟨0, 0, 0⟩ ⟨_, _, _, rfl, (startS_ok (Q := Q) S h₀ ha).1⟩ (by simp) ha (fun _ m => m)
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have rate := rate_le (T := T) (N := n) (M := T ^ 2) (B := B) (R := R) hP c five (by omega)
  have led := led.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 3 ≤ 6 * T ^ 2 by omega)) _).trans_eq (Nat.mul_add _ _ _).symm)
  have total := (led.trans (Nat.mul_le_mul_left _ rate)).trans_eq
    (show 6 * T ^ 2 * (V.unit (n + T ^ 2 + B + 3) 0 * (R + 1) ^ 2 * (c + 1) * (T + n / T ^ 2 + T ^ 2 / T + 1)) =
      V.unit (n + 3 + T ^ 2 + B) 0 * (R + 1) ^ 2 * (c + 1) * (6 * T ^ 2 * (T + n / T ^ 2 + T ^ 2 / T + 1)) by
        rw [size]; ring)
  have real := stepsR (total.trans (stepsS (6 * T ^ 2)))
  have L0 : 0 ≤ L := mul_nonneg (O8.mainConst_nonneg _ _ _) (pow_nonneg (Real.log_nonneg (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have := Nat.cast_nonneg (α := ℝ) B
    linarith)) _)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cube : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = n := by
    rw [← Real.rpow_add n0, ← Real.rpow_add n0]; norm_num
  have t := O8.side_real h2
  rw [ht'] at t
  have t0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  unfold cubeMemory
  rw [Nat.cast_add]
  calc (cubePrep (spaceOps O Q c) B a₀ T words : ℝ) + _
      ≤ n * L + ((6 * T ^ 2 : ℕ) : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) * L) := add_le_add prep (real.trans_eq (by ring))
    _ ≤ n * L + (6 * (5 * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) * ((n : ℝ) ^ (1 / 3 : ℝ) * L) := by
        push_cast
        have : (T : ℝ) ^ 2 ≤ (5 * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) t 2
        gcongr
    _ = n * L + 150 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) * L := by ring
    _ = 151 * (n * L) := by rw [cube]; ring

/-- **The final theorem with memory**, from the contract `ChainWorst` of the structure that is built again and again. -/
theorem cubeSpace_of {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) {P Q : Price} {c k : ℕ} (hk : Q.e + 2 = k)
    (hP : P.e ≤ Q.e) (hQ : 1 ≤ Q.e) (hc : 1 ≤ c)
    (good : ∀ T R, 5 ≤ T → ChainWorst (O T (T ^ 2) R) P T c) (first : ∀ T R, 5 ≤ T → ChainStart (O T (T ^ 2) R) Q T c) (C : ℕ → ℝ)
    (hC : ∀ q, 1 ≤ q → 151 * O8.mainConst (spacePrice P Q) c q ≤ C q) :
    (∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C := C (2 * a + 8 + e)
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineSpace (O T (T ^ 2) R) (spaceOps (O T (T ^ 2) R) Q c) B a₀ policy s (n * (C * Real.log (n + B) ^ k))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) (n * (C * Real.log (n + B) ^ k)) T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineSpace (O T (T ^ 2) R) (spaceOps (O T (T ^ 2) R) Q c) (n ^ b) a₀ policy s (C * (n : ℝ) ^ (1 + ε))
            (C * (n : ℝ) ^ (1 / 3 + ε)) (C * (n : ℝ) ^ (1 + ε))
            T words) := by
  have within {a₀ : Arr} {B : ℕ} {policy : List ℕ → ℕ × ℤ} (h : ∀ y, some y ∈ a₀ → |y| ≤ B) (h' : ∀ seen, |(policy seen).2| ≤ B) :
      Within B policy a₀ := ⟨fun y m => h y (by simpa [DynLIS.vals] using m), h'⟩
  subst hk
  -- one run, with the constant `151 C₀`
  have one (a e : ℕ) (a₀ : Arr) (n : ℕ) (hn : a₀.length = n) (h2 : 2 ≤ n) (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ)
      (h : ∀ y, some y ∈ a₀ → |y| ≤ B) (h' : ∀ seen, |(policy seen).2| ≤ B) (hs : s ≤ n ^ a) {p t m : ℝ}
      (hp : n * (O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * Real.log (n + B) ^ (Q.e + 2)) ≤ p)
      (ht : (n : ℝ) ^ (1 / 3 : ℝ) * (O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * Real.log (n + B) ^ (Q.e + 2)) ≤ t)
      (hm : 151 * (n * (O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * Real.log (n + B) ^ (Q.e + 2))) ≤ m) :
      1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ (FineSpace (O (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) (2 * a + 8 + e)))
        (spaceOps (O (side (n + 3)) (side (n + 3) ^ 2) (repetitions (n + 3) (2 * a + 8 + e))) Q c) B
        a₀ policy s p t m (w := Shared.width (side (n + 3)) (side (n + 3) ^ 2)) (side (n + 3))) :=
    prob_supports hc a e a₀ hn h2 policy s hs rfl rfl fun words ok =>
      (fine_words h2 (by omega) rfl rfl (good _ _ (O8.side_five _)) (first _ _ (O8.side_five _)) hP hQ hc hn (within h h') ok).mono hp ht hm
  have nonneg (n B : ℕ) (h2 : 2 ≤ n) (k : ℕ) : 0 ≤ Real.log (n + B) ^ k := pow_nonneg (Real.log_nonneg (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have := Nat.cast_nonneg (α := ℝ) B
    linarith)) _
  refine ⟨fun a e a₀ n hn h2 => ?_, fun a e b ε hε => ?_⟩
  · intro C' T R w
    have C0 := O8.mainConst_nonneg (spacePrice P Q) c (2 * a + 8 + e)
    have le : 151 * O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) ≤ C' := hC _ (by omega)
    have le' : O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) ≤ C' := le_trans (by linarith) le
    refine ⟨(O8.bits_real (spacePrice P Q) c h2 _).trans (mul_le_mul_of_nonneg_right le' (sq_nonneg _)), fun B policy s h h' hs => ?_⟩
    have l0 := nonneg n B h2 (Q.e + 2)
    refine one a e a₀ n hn h2 B policy s h h' hs ?_ ?_ ?_
    · gcongr
    · rw [mul_comm C', mul_assoc]; gcongr
    · calc _ = (n : ℝ) * (151 * O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * Real.log (n + B) ^ (Q.e + 2)) := by ring
        _ ≤ _ := by gcongr
  · obtain ⟨K, K0, rate⟩ := O8.log_rate (Q.e + 2) b hε
    refine ⟨151 * (O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * K), ?_⟩
    intro a₀ n hn h2 T R w policy s h h' hs
    have C0 := O8.mainConst_nonneg (spacePrice P Q) c (2 * a + 8 + e)
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have l := rate n h2
    have l' : O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * Real.log (n + (n ^ b : ℕ)) ^ (Q.e + 2) ≤
        O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * (K * (n : ℝ) ^ ε) := mul_le_mul_of_nonneg_left l C0
    have r0 : 0 ≤ O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * (K * (n : ℝ) ^ ε) := by positivity
    have e1 : (n : ℝ) ^ (1 + ε) = n * (n : ℝ) ^ ε := by rw [Real.rpow_add n0, Real.rpow_one]
    have e2 : (n : ℝ) ^ (1 / 3 + ε) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ ε := Real.rpow_add n0 _ _
    have t0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have a1 := mul_le_mul_of_nonneg_left l' n0.le
    have a2 := mul_le_mul_of_nonneg_left l' t0
    have b1 := mul_nonneg n0.le r0
    have b2 := mul_nonneg t0 r0
    refine one a e a₀ n hn h2 (n ^ b) policy s (by exact_mod_cast h) (by exact_mod_cast h') hs ?_ ?_ ?_
    · refine a1.trans ?_
      rw [e1]
      calc _ ≤ 151 * (n * (O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * (K * (n : ℝ) ^ ε))) := by linarith
        _ = _ := by ring
    · refine a2.trans ?_
      rw [e2]
      calc _ ≤ 151 * ((n : ℝ) ^ (1 / 3 : ℝ) * (O8.mainConst (spacePrice P Q) c (2 * a + 8 + e) * (K * (n : ℝ) ^ ε))) := by linarith
        _ = _ := by ring
    · refine (mul_le_mul_of_nonneg_left a1 (by norm_num)).trans (le_of_eq ?_)
      rw [e1]; ring

/-- The first half for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the random words, and then
plays `policy g`. The probability is over both. -/
theorem cubeSpace_coins_of {State : ℕ → ℕ → ℕ → Type} (O : ∀ T M R, ChainOps (State T M R) M R) {P Q : Price} {c k : ℕ} (hk : Q.e + 2 = k)
    (hP : P.e ≤ Q.e) (hQ : 1 ≤ Q.e) (hc : 1 ≤ c)
    (good : ∀ T R, 5 ≤ T → ChainWorst (O T (T ^ 2) R) P T c) (first : ∀ T R, 5 ≤ T → ChainStart (O T (T ^ 2) R) Q T c) (C : ℕ → ℝ)
    (hC : ∀ q, 1 ≤ q → 151 * O8.mainConst (spacePrice P Q) c q ≤ C q) :
    ∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C := C (2 * a + 8 + e)
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          FineSpace (O T (T ^ 2) R) (spaceOps (O T (T ^ 2) R) Q c) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ k))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) (n * (C * Real.log (n + B) ^ k)) T z.2 := by
  intro a e a₀ n hn h2 C' T R w Γ coins ne B policy s hB hB' hs
  have one (g : Γ) := ((cubeSpace_of O hk hP hQ hc good first C hC).1 a e a₀ n hn h2).2 B (policy g) s hB (hB' g) hs
  exact prob_coins (p := fun g (words : Fin R → Fin (2 ^ w)) => FineSpace (O T (T ^ 2) R) (spaceOps (O T (T ^ 2) R) Q c) B a₀ (policy g) s
    (n * (C' * Real.log (n + B) ^ k)) (C' * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ k) (n * (C' * Real.log (n + B) ^ k)) T words) ne fun g _ => one g

end RangeLIS.Headline
