import RangeLIS.Machine.BelowRoomNum

/-!
# The third theorem from the conditions `Safe`

**`below_half : SafeStmt → BelowHalfLIS`** (both in `BelowRoomClaim.lean`). The programs are `initV K e a c` and `progV K e a c`, with `K`, `e` from the counted theorem (`Headline/BelowHalf.lean`), from which also come the bounds for the costs, the
counted memory, and the probability. The exponent is that of the counted theorem plus one: a step of the machine programs costs `L` for each counted step, and `L` is a constant times `bits`.

What it does NOT say:
* that `SafeStmt` is true: this is a **hypothesis** here; `safe_stmt` in `BelowJoin.lean` proves it;
* that reachable pairs are the memory of a word RAM (dead pairs must be used again for that); how large `W`, `C`, `k` are.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open RangeLIS.BelowHalf (Policy)
open RangeLIS.BelowHalf.Odds (numBits numDraws tapes)
open RangeLIS.BelowHalf.Frame (rangeLisS)
open RangeLIS.BelowHalf.Frame.Layers (startG startG_eq)
open Final (Tree Op Play Amortised Correct bits)

/-- The conditions of `room_play`, for a counted memory of at most `Z` words. -/
theorem fits_of {σ : Setting} {K e a c G n B Z : ℕ} {ω : List Bool} {A : List ℤ} (ok : SafeOk K e a c G) (wide : Wide σ K e a c G n B) (hA : A.length = n) (hn : 1 ≤ n) (hB : ∀ y ∈ A, |y| ≤ B)
    (long : numBits a c n ≤ ω.length) (mem : Mem K e a c (ω.take (numBits a c n)) A Z) (start : (startG K e a c (ω.take (numBits a c n)) A).cost ≤ Z) (tape : numBits a c n ≤ Z)
    (big : (3 * Z + 264) * (4 * n + 1) ≤ σ.lim) (small : n + B ≤ σ.lim) : StartFit σ K e a c ω A ∧ Fit K e a c (ω.take (numBits a c n)) A σ B := by
  subst hA
  have l : (ω.take (numBits a c A.length)).length = numBits a c A.length := List.length_take_of_le long
  have b1 : 3 * Z + 264 ≤ σ.lim := (Nat.le_mul_of_pos_right _ (by omega)).trans big
  have b2 : 3 * Z + 64 * A.length + 200 ≤ σ.lim := by nlinarith
  have b3 : Z + 4 * A.length * (Z + 1) + 1 ≤ σ.lim := by nlinarith
  have g : ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < A.length ∧ |x.2| ≤ B) → ∀ x ∈ as, x.1 < A.length := fun as h x hx => (h x hx).1
  exact ⟨⟨long, by omega, ok.start σ _ B _ A wide rfl hn hB l, by omega⟩,
    fun z hz => σ.small z (hz.trans (small.trans σ.lim_le)),
    fun as h st x v hx hv => ⟨ok.assign σ _ B _ A wide rfl hn hB l as h st x v hx hv, (assign_cost mem (g as h) hx v).trans b3⟩,
    fun as h st i j hi hj => ⟨ok.ask σ _ B _ A wide rfl hn hB l as h st i j hi hj, (query_at mem (g as h) i j).trans (by omega)⟩⟩

/-- As `CubeFinal.runs_more`. -/
theorem runs_late {M : Final.Machine} {S t t' : ℕ} {h h' : Final.Heap} {p x v : Final.Word} (r : Final.Runs M S t h p x h' v) (ht : t ≤ t') : Final.Runs M S t' h p x h' v := by
  obtain ⟨⟨c, z, e⟩, w⟩ := r
  have stay : ∀ j, Final.steps M (t + j) ⟨h, true, p, x, .num 0⟩ = some ⟨h', false, c, v, .num z⟩ := fun j => by rw [Sim.steps_add, e]; exact Sim.steps_stay j
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨⟨c, z, stay j⟩, fun i hi s hs => ?_⟩
  by_cases le : i ≤ t
  · exact w i le s hs
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le le)
    rw [stay m] at hs
    cases hs
    exact w t le_rfl _ e

theorem run_mono {M : Final.Machine} {p : Final.Word} {policy : List ℤ → Op} {S S' : ℕ} (hS : S ≤ S') : ∀ {s : ℕ} {h : Final.Heap} {d : Final.Word} {seen : List ℤ} {es : List Final.Event},
    Final.Run M p policy S s h d seen es → Final.Run M p policy S' s h d seen es
  | 0, _, _, _, _, r => r
  | _ + 1, _, _, _, _, ⟨t, h', v, d', z, es', r1, r2, r3, r4⟩ => ⟨t, h', v, d', z, es', runs_mono r1 hS, r2, r3, run_mono hS r4⟩

theorem play_mono {L : ℕ} {tape₀ tape : List ℕ} {I P i : Tree} {A : List (Option ℤ)} {policy : List ℤ → Op} {t₀ t₁ S S' s : ℕ} {es : List Final.Event} (h : Play L tape₀ tape I P i A policy t₀ S s es)
    (ht : t₀ ≤ t₁) (hS : S ≤ S') : Play L tape₀ tape I P i A policy t₁ S' s es :=
  let ⟨h1, h2, h3, h', d, r1, r2⟩ := h
  ⟨h1, h2, h3, h', d, runs_late (runs_mono r1 hS) ht, run_mono hS r2⟩

/-- **One tape**: the run and its bounds, for a counted memory `Λ n` with `Λ ≤ c₀ ℓ ^ p`. -/
theorem one_tape {σ : Setting} {K e a c G n B Λ W ℓ p c₀ c₂ X : ℕ} {ω : List Bool} {A : List ℤ} {I P : Tree} {policy : List ℤ → Op} (hI : I.val = initV K e a c) (hP : P.val = progV K e a c)
    (fI : I.Fits (W * ℓ)) (fP : P.Fits (W * ℓ)) (hW : 1 ≤ W) (ok : SafeOk K e a c G) (ag : Sim.Matches σ ⟨W * ℓ, []⟩) (wide : Wide σ K e a c G n B) (hA : A.length = n) (hn : 1 ≤ n) (hℓ : ℓ = bits n B)
    (hB : ∀ y ∈ A, |y| ≤ B) (long : numBits a c n ≤ ω.length) (hΛ : Λ ≤ c₀ * ℓ ^ p) (hc : 64 * (2 * a + c + 12) + 7 ≤ c₂) (big : 2 ^ ((Nat.log 2 c₀ + p + 15) * ℓ) ≤ σ.lim) (tape : numBits a c n ≤ Λ)
    (start : (startG K e a c (ω.take (numBits a c n)) A).cost ≤ Λ * n) (mem : Mem K e a c (ω.take (numBits a c n)) A (Λ * n)) (fair : Fair n B policy)
    (h1 : startK W c₀ * (n * ℓ ^ (p + 1)) ≤ X) (h2 : roomK I P W c₂ c₀ * (n * ℓ ^ (p + 1)) ≤ X) (s : ℕ) :
    Play (W * ℓ) (ω.map Bool.toNat) [] I P (.num B) (A.map some) policy X X s (((rangeLisS K e a c).play (ω.take (numBits a c n)) A (polOf policy) s).map (toEv σ)) := by
  subst hA
  have ℓ1 : 1 ≤ ℓ := hℓ ▸ bits_pos _ B
  have hZ : Λ * A.length ≤ c₀ * (ℓ ^ p * A.length) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hΛ
  have tape' : numBits a c A.length ≤ Λ * A.length := tape.trans (Nat.le_mul_of_pos_right _ hn)
  have b1 := lt_bits A.length B
  rw [← hℓ] at b1
  have b2 : 2 ^ ℓ ≤ σ.lim := (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))).trans big
  have b3 : 2 ^ ℓ ≤ 2 ^ (W * ℓ) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hW)
  obtain ⟨f1, f2⟩ := fits_of ok wide rfl hn hB long mem start tape' ((costs_small hℓ hZ).trans big) (by omega)
  have run := room_play hI hP fI fP (B := B) (by omega) ag wide.whole wide.slow wide.room hB f1 f2 mem fair s
  have hN : headN a c A ≤ (2 * c₀ + 7) * (ℓ ^ p * A.length) := by
    have h1 := headN_le (a := a) (c := c) (A := A)
    have h2 : A.length ≤ ℓ ^ p * A.length := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ ℓ1)
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hd : numDraws a c A.length + 7 ≤ c₂ * ℓ := by
    have h1 := draws_le (B := B) hn a c
    have h2 := Nat.mul_le_mul_right ℓ hc
    rw [← hℓ] at h1
    rw [Nat.add_mul] at h2
    omega
  obtain ⟨t1, t2⟩ := room_num (σ := σ) I P hn ℓ1 ag.word hd hΛ hN (start.trans hZ)
  exact play_mono run (t1.trans h1) (t2.trans h2)

/-- The time, as a real number and as a number of steps. -/
theorem time_num {W ℓ p c₀ Λ k : ℕ} {x : ℝ} (hx : 1 ≤ x) (hℓ : 1 ≤ ℓ) (hΛ : Λ ≤ c₀ * ℓ ^ p) (hk : W * (opA + opB * c₀) + 1 ≤ k) :
    ((W * ℓ * opA : ℕ) : ℝ) + ((W * ℓ * opB : ℕ) : ℝ) * (Λ * x) ≤ (⌊x * ((k * ℓ ^ (p + 1) : ℕ) : ℝ)⌋₊ : ℝ) := by
  have h1 : W * ℓ * opA + W * ℓ * opB * Λ + 1 ≤ k * ℓ ^ (p + 1) := by
    have h2 : 1 ≤ ℓ ^ p := Nat.one_le_pow _ _ hℓ
    calc _ ≤ W * ℓ * opA * ℓ ^ p + W * ℓ * opB * (c₀ * ℓ ^ p) + ℓ ^ (p + 1) := Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ h2) (Nat.mul_le_mul_left _ hΛ)) (Nat.one_le_pow _ _ hℓ)
      _ = (W * (opA + opB * c₀) + 1) * ℓ ^ (p + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have h3 := (Nat.cast_le (α := ℝ)).2 h1
  have h4 := Nat.lt_floor_add_one (x * ((k * ℓ ^ (p + 1) : ℕ) : ℝ))
  have h5 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hx)
  have h6 : ((W * ℓ * opA : ℕ) : ℝ) ≤ x * ((W * ℓ * opA : ℕ) : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hx
  generalize (⌊x * ((k * ℓ ^ (p + 1) : ℕ) : ℝ)⌋₊ : ℝ) = t at *
  generalize ((k * ℓ ^ (p + 1) : ℕ) : ℝ) = y at *
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul (W * ℓ * opB), Nat.cast_one] at h5
  nlinarith

/-- **The third theorem**, from the conditions of the three programs. -/
theorem below_half (safe : SafeStmt) : BelowHalfLIS := by
  intro a c
  obtain ⟨K, e, C, p, head⟩ := Headline.BelowHalf a c
  obtain ⟨G, ok⟩ := safe K e a c
  obtain ⟨I, hI⟩ := tree_of (initV K e a c)
  obtain ⟨P, hP⟩ := tree_of (progV K e a c)
  obtain ⟨lI, fI⟩ := tree_fits I
  obtain ⟨lP, fP⟩ := tree_fits P
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = C * 2 ^ p := ⟨_, rfl⟩
  obtain ⟨G', hG⟩ : ∃ G', G' = G + (Nat.log 2 c₀ + p + 15) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1024 + 2 * G' + 8 * (Nat.log 2 (topQ K e a c + 1) + 1) + lI + lP := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = startK W c₀ + roomK I P W (64 * (2 * a + c + 12) + 7) c₀ + (W * (opA + opB * c₀) + 1) := ⟨_, rfl⟩
  refine ⟨I, P, W, k, p + 1, ?_⟩
  intro n B A policy hA hn hB fair b r play
  obtain ⟨tape, det, odds, -⟩ := head n A hn hA
  have ℓ1 : 1 ≤ bits n B := bits_pos n B
  have hΛ := lam_le (B := B) hn C p
  rw [← hc₀] at hΛ
  generalize C * (Nat.log 2 (n + 2) + 1) ^ p = Λ at tape det hΛ
  have hWℓ : W ≤ W * bits n B := Nat.le_mul_of_pos_right _ ℓ1
  obtain ⟨σ, ag, tight, whole, lim, slow, room⟩ := setting_of (W := W) (G := G') (Q := topQ K e a c) ℓ1 (by omega) (by omega) (by omega)
  have up : ∀ m ≤ G', 2 ^ (m * bits n B) ≤ σ.lim := fun m hm => lim ▸ Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hm)
  have wide : Wide σ K e a c G n B := ⟨tight, whole, slow, room, no_tape ag, up G (by omega)⟩
  have short : numBits a c n ≤ r := numBits_short hn a c
  have nb : ∀ m ≤ k, m * (n * bits n B ^ (p + 1)) ≤ n * b := fun m hm => (Nat.mul_le_mul_right _ hm).trans (le_of_eq (by ring))
  have valid : (polOf policy).Valid n := valid_of fair
  have key : ∀ (ω : Fin r → Bool) (s : ℕ), play ω s (((rangeLisS K e a c).play ((List.ofFn ω).take (numBits a c n)) A (polOf policy) s).map (toEv σ)) := fun ω s =>
    one_tape hI hP (fI _ (by omega)) (fP _ (by omega)) (by omega) ok ag wide hA hn rfl hB (short.trans_eq List.length_ofFn.symm) hΛ le_rfl (up _ (by omega)) tape (det _).1
      (mem_of_stores fun π hπ s => ((det _).2 π (hA ▸ hπ) s).2.2) fair (nb _ (by omega)) (nb _ (by omega)) s
  have fast : ∀ (ω : Fin r → Bool) (s : ℕ), Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ (((rangeLisS K e a c).play ((List.ofFn ω).take (numBits a c n)) A (polOf policy) s).map (toEv σ)) := fun ω s => by
    refine amortised_of ((det _).2 _ valid s).1 ?_
    have hL : σ.L = W * bits n B := ag.word
    rw [hL]
    exact time_num (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)) ℓ1 hΛ (by omega)
  exact ⟨fun ω s => ⟨_, key ω s, fast ω s⟩, odds_of short _ _ (odds _ valid) fun ω good s hs => ⟨_, key ω s, fast ω s, correct_of (good s hs)⟩⟩

end RangeLIS.Machine.BelowRoom
