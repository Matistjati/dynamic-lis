import RangeLIS.Machine.BelowRoomCost

/-!
# Numbers for the third theorem: the bounds, the setting, the tape

`bits n B` is `ℓ` here. `room_num`: preprocessing and the pairs in use are at most a constant times `n ℓ^(p + 1)`, if the counted memory is `c ℓ^p n`. `costs_small`: the counts are at most `2 ^ (G ℓ)`, where the constant `c₀` is in `G` only with its logarithm. `setting_of`: a setting for words of `W ℓ`
bits; the constant `Q` of the programs is in `W` only with its logarithm. `odds_of`: a longer tape does not change the probability of an event about its first bits.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowRoom

open RangeLIS.BelowHalf.Odds (numBits numDraws wordBits tapes)
open RangeLIS.Headline (prob)
open Final (Tree bits)

/-! ### The number of bits -/

theorem bits_pos (n B : ℕ) : 1 ≤ bits n B := Nat.succ_pos _

theorem lt_bits (n B : ℕ) : n + B + 1 < 2 ^ bits n B := by
  unfold bits; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _

theorem log_le {n B : ℕ} (hn : 1 ≤ n) : Nat.log 2 (n + 2) ≤ bits n B := by
  have h : Nat.log 2 (n + 2) < bits n B + 1 := Nat.log_lt_of_lt_pow (by omega) (by have := lt_bits n B; rw [pow_succ]; omega)
  omega

theorem word_le {n B : ℕ} (hn : 1 ≤ n) : wordBits n ≤ 8 * bits n B := by
  have h1 : wordBits n ≤ Nat.log 2 (n + 2) + 1 + 6 := BelowHalf.Odds.wordBits_le n
  have := log_le (B := B) hn
  have := bits_pos n B
  omega

theorem draws_le {n B : ℕ} (hn : 1 ≤ n) (a c : ℕ) : numDraws a c n ≤ 64 * (2 * a + c + 12) * bits n B := by
  unfold numDraws
  calc _ ≤ 8 * ((2 * a + c + 12) * (8 * bits n B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (word_le hn))
    _ = _ := by ring

theorem numBits_short {n B : ℕ} (hn : 1 ≤ n) (a c : ℕ) : numBits a c n ≤ 512 * (2 * a + c + 12) * bits n B ^ 2 := by
  unfold numBits
  calc _ ≤ 64 * (2 * a + c + 12) * bits n B * (8 * bits n B) := Nat.mul_le_mul (draws_le hn a c) (word_le hn)
    _ = _ := by ring

theorem lam_le {n B : ℕ} (hn : 1 ≤ n) (C p : ℕ) : C * (Nat.log 2 (n + 2) + 1) ^ p ≤ C * 2 ^ p * bits n B ^ p := by
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := log_le (B := B) hn; have := bits_pos n B; omega) _)

/-! ### Preprocessing and memory -/

noncomputable def startK (W c₀ : ℕ) : ℕ := W * (C.RangeLIS.BelowHalf.Frame.Layers.headG.k + 100 + C.RangeLIS.BelowHalf.Frame.Layers.headG.req * (2 * c₀ + 7)) +
  W * (C.RangeLIS.BelowHalf.Frame.Layers.startG.k + 100 + C.RangeLIS.BelowHalf.Frame.Layers.startG.req * c₀) + 20
noncomputable def roomK (I P : Tree) (W c₂ c₀ : ℕ) : ℕ := P.pairs + stepK * ((W + c₂) * (c₀ + 1)) + 20 * (I.pairs + P.pairs + 5 + 3 * startK W c₀ + 4 * c₀)

theorem lin {L W ℓ k r N c Y : ℕ} (hL : L = W * ℓ) (hY : 1 ≤ Y) (h : N ≤ c * Y) : L * (k + r * N) ≤ W * (k + r * c) * (ℓ * Y) := by
  subst hL
  have h1 : k + r * N ≤ (k + r * c) * Y := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hY) (Nat.mul_le_mul_left _ h)
  calc _ ≤ W * ℓ * ((k + r * c) * Y) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

theorem room_num {σ : Setting} (I P : Tree) {d n Λ W ℓ p c₀ c₂ N₁ N₂ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hL : σ.L = W * ℓ) (hd : d + 7 ≤ c₂ * ℓ) (hΛ : Λ ≤ c₀ * ℓ ^ p) (h1 : N₁ ≤ (2 * c₀ + 7) * (ℓ ^ p * n))
    (h2 : N₂ ≤ c₀ * (ℓ ^ p * n)) : initT σ N₁ N₂ ≤ startK W c₀ * (n * ℓ ^ (p + 1)) ∧ roomS σ I P d n (Λ * n) (initT σ N₁ N₂) ≤ roomK I P W c₂ c₀ * (n * ℓ ^ (p + 1)) := by
  have hp : 1 ≤ ℓ ^ p := Nat.one_le_pow _ _ hℓ
  have hX : n * ℓ ^ (p + 1) = ℓ * (ℓ ^ p * n) := by ring
  rw [hX]
  have hYn : n ≤ ℓ ^ p * n := Nat.le_mul_of_pos_left _ hp
  have hZ : Λ * n ≤ c₀ * (ℓ ^ p * n) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hΛ
  generalize ℓ ^ p * n = Y at *
  have hY : 1 ≤ Y := hn.trans hYn
  have hXY : Y ≤ ℓ * Y := Nat.le_mul_of_pos_left _ hℓ
  have t : initT σ N₁ N₂ ≤ startK W c₀ * (ℓ * Y) := by
    have a1 := lin (k := C.RangeLIS.BelowHalf.Frame.Layers.headG.k + 100) (r := C.RangeLIS.BelowHalf.Frame.Layers.headG.req) hL hY h1
    have a2 := lin (k := C.RangeLIS.BelowHalf.Frame.Layers.startG.k + 100) (r := C.RangeLIS.BelowHalf.Frame.Layers.startG.req) hL hY h2
    unfold initT startK
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add a1 a2) (Nat.le_mul_of_pos_right _ (hY.trans hXY))
  refine ⟨t, ?_⟩
  generalize initT σ N₁ N₂ = t₀ at *
  have b : baseS I P n (Λ * n) t₀ ≤ (I.pairs + P.pairs + 5 + 3 * startK W c₀ + 4 * c₀) * (ℓ * Y) := by
    have hc := hZ.trans (Nat.mul_le_mul_left c₀ hXY)
    have hi := Nat.le_mul_of_pos_right (I.pairs + P.pairs) (hY.trans hXY)
    unfold baseS
    simp only [Nat.add_mul, Nat.mul_assoc] at hi ⊢
    have hn' : n ≤ ℓ * Y := hYn.trans hXY
    have h1' : 1 ≤ ℓ * Y := hY.trans hXY
    generalize ℓ * Y = X at *
    omega
  have s : (σ.L + (d + 7)) * (Λ * n + 1) ≤ (W + c₂) * (c₀ + 1) * (ℓ * Y) := by
    calc _ ≤ ((W + c₂) * ℓ) * ((c₀ + 1) * Y) := Nat.mul_le_mul (by rw [hL, Nat.add_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      _ = _ := by ring
  unfold roomS stepS roomK
  have u : 1 ≤ ℓ * Y := hY.trans hXY
  generalize baseS I P n (Λ * n) t₀ = b₀ at *
  generalize I.pairs + P.pairs + 5 + 3 * startK W c₀ + 4 * c₀ = b₁ at *
  generalize stepK = q
  generalize ℓ * Y = X at *
  calc _ ≤ P.pairs * X + (q * ((W + c₂) * (c₀ + 1) * X) + 20 * (b₁ * X)) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ u) (Nat.add_le_add (Nat.mul_le_mul_left q s) (Nat.mul_le_mul_left 20 b))
    _ = _ := by ring

/-! ### Counts -/

theorem costs_small {n B ℓ p c₀ Z : ℕ} (hℓ : ℓ = bits n B) (hZ : Z ≤ c₀ * (ℓ ^ p * n)) : (3 * Z + 264) * (4 * n + 1) ≤ 2 ^ ((Nat.log 2 c₀ + p + 15) * ℓ) := by
  have h1 : 1 ≤ ℓ := hℓ ▸ bits_pos n B
  have h2 : n + 1 ≤ 2 ^ ℓ := by have := lt_bits n B; rw [← hℓ] at this; omega
  have h3 : ℓ ^ p ≤ 2 ^ (p * ℓ) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h4 : c₀ ≤ 2 ^ ((Nat.log 2 c₀ + 1) * ℓ) := (Nat.lt_pow_succ_log_self (by norm_num) c₀).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ h1))
  rw [show Nat.log 2 c₀ + p + 15 = (Nat.log 2 c₀ + 1) + p + 14 by ring]
  generalize Nat.log 2 c₀ + 1 = l at *
  have h5 : Z ≤ 2 ^ ((l + p + 1) * ℓ) := by
    refine hZ.trans ((Nat.mul_le_mul h4 (Nat.mul_le_mul h3 (Nat.le_of_succ_le h2))).trans (le_of_eq ?_))
    rw [← pow_add, ← pow_add]; congr 1; ring
  have h6 : 2 ^ 9 ≤ 2 ^ (9 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 2 ^ 2 ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : 1 ≤ 2 ^ ((l + p + 1) * ℓ) := Nat.one_le_two_pow
  calc _ ≤ (2 ^ 9 * 2 ^ ((l + p + 1) * ℓ)) * (2 ^ 2 * 2 ^ ℓ) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (2 ^ (9 * ℓ) * 2 ^ ((l + p + 1) * ℓ)) * (2 ^ (2 * ℓ) * 2 ^ ℓ) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h6) (Nat.mul_le_mul_right _ h7)
    _ ≤ _ := by rw [← pow_add, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-! ### The setting -/

theorem tree_of : ∀ v : V, ∃ t : Tree, t.val = v
  | .int z => ⟨.num z, rfl⟩
  | .pair a b => let ⟨s, hs⟩ := tree_of a; let ⟨t, ht⟩ := tree_of b; ⟨.pair s t, by rw [← hs, ← ht]; rfl⟩

theorem tree_fits : ∀ t : Tree, ∃ L₀, ∀ L ≥ L₀, t.Fits L
  | .num z => ⟨Nat.log 2 z.natAbs + 1, fun L h => (Nat.lt_pow_succ_log_self (by norm_num) z.natAbs).trans_le (Nat.pow_le_pow_right (by norm_num) h)⟩
  | .pair a b => let ⟨m, hm⟩ := tree_fits a; let ⟨n, hn⟩ := tree_fits b; ⟨max m n, fun L h => ⟨hm L (le_of_max_le_left h), hn L (le_of_max_le_right h)⟩⟩

theorem setting_of {W G Q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h1 : 1024 ≤ W) (h2 : 2 * G ≤ W) (h3 : 8 * (Nat.log 2 (Q + 1) + 1) ≤ W) :
    ∃ σ : Setting, Sim.Matches σ ⟨W * ℓ, []⟩ ∧ Tight σ ∧ σ.W = σ.L ∧ σ.lim = 2 ^ (G * ℓ) ∧ σ.Slow 2 ∧ σ.Room Q := by
  have hL : W ≤ W * ℓ := Nat.le_mul_of_pos_right _ hℓ
  have g : G * ℓ ≤ W * ℓ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc G * ℓ * 2 = 2 * G * ℓ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  generalize W * ℓ = L at *
  obtain ⟨m, hm⟩ : ∃ m, m = L / 8 := ⟨_, rfl⟩
  have hQ : Q + 1 ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by norm_num) (Q + 1)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : (Q + 1) * L ≤ 2 ^ (L / 2 - 1) := by
    have h5 : m < 2 ^ m := Nat.lt_two_pow_self
    calc (Q + 1) * L ≤ 2 ^ m * 2 ^ (m + 3) := Nat.mul_le_mul hQ (by rw [pow_add]; omega)
      _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨σ, m1, m2, m3, m4, m5, m6, -⟩ := exists_tight ⟨L, []⟩ (h1.trans hL) (by simp) (2 ^ (G * ℓ)) 2 Q Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) g) (show 16 * 2 + 4 ≤ L by omega) h4
  exact ⟨σ, m1, m2, m3, m4, m5, m6⟩

/-! ### The tape -/

theorem odds_of {N r : ℕ} (h : N ≤ r) (P : List Bool → Prop) (R : (Fin r → Bool) → Prop) {δ : ℝ} (hP : δ ≤ prob (tapes N) P) (imp : ∀ ω, P ((List.ofFn ω).take N) → R ω) :
    δ * 2 ^ r ≤ Nat.card {ω : Fin r → Bool // R ω} := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have c1 : ((tapes N).filter P).card = Nat.card {f : Fin N → Bool // P (List.ofFn f)} := by
    rw [tapes, Finset.filter_map, Finset.card_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have c2 : Nat.card ({f : Fin N → Bool // P (List.ofFn f)} × (Fin m → Bool)) ≤ Nat.card {ω : Fin (N + m) → Bool // R ω} := by
    refine Nat.card_le_card_of_injective (fun q => ⟨Fin.append q.1.1 q.2, imp _ ?_⟩) ?_
    · rw [List.ofFn_fin_append, List.take_left' List.length_ofFn]; exact q.1.2
    · rintro ⟨⟨f, hf⟩, g⟩ ⟨⟨f', hf'⟩, g'⟩ e
      have e := Subtype.ext_iff.1 e
      dsimp only at e
      have e1 : f = f' := funext fun i => by have := congrFun e (Fin.castAdd m i); rwa [Fin.append_left, Fin.append_left] at this
      have e2 : g = g' := funext fun i => by have := congrFun e (Fin.natAdd N i); rwa [Fin.append_right, Fin.append_right] at this
      subst e1 e2; rfl
  rw [Nat.card_prod, ← c1, Nat.card_eq_fintype_card (α := Fin m → Bool), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at c2
  unfold prob at hP
  rw [BelowHalf.Odds.card_tapes, le_div_iff₀ (by positivity)] at hP
  push_cast at hP
  calc δ * 2 ^ (N + m) = δ * 2 ^ N * 2 ^ m := by rw [pow_add]; ring
    _ ≤ (((tapes N).filter P).card : ℝ) * 2 ^ m := mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ _ := by exact_mod_cast c2

end RangeLIS.Machine.BelowRoom
