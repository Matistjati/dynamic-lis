module

public import RangeLIS.BelowHalf.SizeEpoch

/-!
# The bounds of `SizeMain.lean` as powers of `n`

**`bounds`** and **`inside_bounds`**: every bound that occurs in `LeafSize`, `LowSize`, `HighSize` and `PartSize`, with at most `E` phases, is at most `2 ^ 64 (n + 2) ^ 5`. The constants are not optimised. This is a
statement about the bounds only; which numbers of the state they cover is said by `stored_small` (`SizeClosed.lean`) with `Words.state` (`SizeWords.lean`). The limits `U`, `Q` and the credit are
**not** below `2 ^ 64 (n + 2) ^ 5`: they have the factor `K (lg n) ^ e` (`limits_size` in `SizeFrame.lean`). There is also `words_size` for the random words.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K9 (size code shortCap legCap)
open Odds (gridN)
open Scale (side)
open Piece (base)

theorem lg_self {x : ℕ} (h : 3 ≤ x) : lg x ≤ x := by
  refine DynLIS.CubeBlock.K3.lg_le_of_lt ?_
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ x by omega)
  have := Nat.lt_two_pow_self (n := y)
  rw [pow_succ]; omega

/-- **The readings of the new indices**: a power of the coordinates. -/
theorem base_le {H n B : ℕ} (h1 : H ≤ B) (h2 : n ≤ B) (h3 : 8 ≤ B) : base H n ≤ 10 ^ 4 * (B : ℤ) ^ 5 := by
  have s : size n + 6 ≤ 27 * B ^ 2 := by
    have : n ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left h2 2
    have : 8 ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left h3 2
    have e : size n = 26 * n ^ 2 + 6 := by unfold size; ring
    omega
  have w : (DynLIS.CubeBlock.K3.wide (size n)).val.1 + 1 ≤ 27 * B ^ 2 := by
    have a := (DynLIS.CubeBlock.K3.wide_spec (size n)).2.2.1
    have b := lg_self (x := size n) (by unfold size; omega)
    omega
  have c : code (2 * H) n ≤ 30 * (B : ℤ) ^ 2 := by
    have : 2 * (2 * (2 * H) + 1) * (2 * n + 3) ≤ 2 * (5 * B) * (3 * B) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
    unfold code; push_cast
    calc _ ≤ 2 * (5 * (B : ℤ)) * (3 * B) := by exact_mod_cast this
      _ = _ := by ring
  have d : (((DynLIS.CubeBlock.K3.wide (size n)).val.1 : ℤ) + 1) ^ 2 * (4 * (2 * H + 1 : ℕ)) ≤ 8748 * (B : ℤ) ^ 5 := by
    have : ((DynLIS.CubeBlock.K3.wide (size n)).val.1 + 1) ^ 2 * (4 * (2 * H + 1)) ≤ (27 * B ^ 2) ^ 2 * (4 * (3 * B)) := Nat.mul_le_mul (Nat.pow_le_pow_left w 2) (by omega)
    calc _ ≤ (27 * (B : ℤ) ^ 2) ^ 2 * (4 * (3 * B)) := by exact_mod_cast this
      _ = _ := by ring
  have e : legCap n (2 * H + 1) ≤ 243 * (B : ℤ) ^ 3 := by
    have : 3 * (2 * H + 1) * (size n + 2) ≤ 3 * (3 * B) * (27 * B ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
    unfold legCap
    calc _ ≤ 3 * (3 * (B : ℤ)) * (27 * B ^ 2) := by exact_mod_cast this
      _ = _ := by ring
  have B0 : (8 : ℤ) ≤ B := by exact_mod_cast h3
  have p1 : (B : ℤ) ^ 2 * 512 ≤ B ^ 5 := by
    have : (8 : ℤ) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by norm_num) B0 3
    calc (B : ℤ) ^ 2 * 512 ≤ B ^ 2 * B ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have p2 : (B : ℤ) ^ 3 * 64 ≤ B ^ 5 := by
    have : (8 : ℤ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) B0 2
    calc (B : ℤ) ^ 3 * 64 ≤ B ^ 3 * B ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have p3 : (B : ℤ) ≤ B ^ 2 := by nlinarith
  have h1' : (H : ℤ) ≤ B := by exact_mod_cast h1
  unfold base shortCap
  push_cast at d ⊢
  linarith

theorem span_nonneg (H N : ℕ) : 0 ≤ Piece.span H N := by unfold Piece.span; positivity

theorem highN_le (n : ℕ) : (highN n : ℤ) ≤ 24576 * ((n : ℤ) + 2) ^ 2 := by
  have g : (gridN n : ℤ) = 64 * (n + 2) := by unfold gridN; push_cast; ring
  have : highN n ≤ 3 * gridN n * (2 * gridN n) := Nat.mul_le_mul_left _ (lg_self (x := 2 * gridN n) (by unfold gridN; omega))
  calc (highN n : ℤ) ≤ 3 * gridN n * (2 * gridN n) := by exact_mod_cast this
    _ = _ := by rw [g]; ring

/-- **The bounds of an index as a power**: coordinates and size at most `p x`, at most `c x ^ 2` events. -/
theorem inside_le {P x p c : ℤ} {m k : ℕ} (hx : 1 ≤ x) (hP : 0 ≤ P) (hp : 0 ≤ p) (h1 : P ≤ p * x) (h2 : (m : ℤ) + 1 ≤ p * x) (h3 : (k : ℤ) ≤ c * x ^ 2) :
    DynLIS.CubeBlock.K9.cap P m ≤ 280 * p ^ 3 * x ^ 5 ∧ DynLIS.CubeBlock.K9.grown P m k ≤ (4 * p + c * (1120 * p ^ 3 + 4 * p)) * x ^ 5 := by
  have x3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have x1 : x ≤ x ^ 3 := by simpa using pow_le_pow_right₀ hx (show 1 ≤ 3 by norm_num)
  have p3 : 0 ≤ p ^ 3 := by positivity
  have hc : DynLIS.CubeBlock.K9.cap P m ≤ 280 * p ^ 3 * x ^ 3 := by
    unfold DynLIS.CubeBlock.K9.cap
    calc 280 * ((m : ℤ) + 1) * P ^ 2 ≤ 280 * (p * x) * (p * x) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨hc.trans (mul_le_mul_of_nonneg_left x3 (by positivity)), ?_⟩
  have c0 : 0 ≤ DynLIS.CubeBlock.K9.cap P m := by unfold DynLIS.CubeBlock.K9.cap; positivity
  have st : DynLIS.CubeBlock.K8.step (DynLIS.CubeBlock.K9.cap P m) m ≤ (1120 * p ^ 3 + 4 * p) * x ^ 3 := by
    unfold DynLIS.CubeBlock.K8.step
    have := mul_le_mul_of_nonneg_left x1 hp
    linarith
  have s0 : 0 ≤ DynLIS.CubeBlock.K8.step (DynLIS.CubeBlock.K9.cap P m) m := by unfold DynLIS.CubeBlock.K8.step; positivity
  have ks : (k : ℤ) * DynLIS.CubeBlock.K8.step (DynLIS.CubeBlock.K9.cap P m) m ≤ c * x ^ 2 * ((1120 * p ^ 3 + 4 * p) * x ^ 3) := mul_le_mul h3 st s0 ((Int.natCast_nonneg k).trans h3)
  have e : c * x ^ 2 * ((1120 * p ^ 3 + 4 * p) * x ^ 3) = c * (1120 * p ^ 3 + 4 * p) * x ^ 5 := by ring
  have m4 : 4 * (m : ℤ) ≤ 4 * p * x ^ 5 := by
    have := mul_le_mul_of_nonneg_left (x1.trans x3) hp
    linarith
  unfold DynLIS.CubeBlock.K9.grown
  linarith

/-- **The insides of the short and leg indices**: of the small pieces after at most `4 E + highN n` events, and of the leaves after at most `E`. -/
theorem inside_bounds {n Y : ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) (ws : List ℕ) : let env := Env.std n (side n) Y ws
    let Λ : ℤ := 2 ^ 64 * ((n : ℤ) + 2) ^ 5
    (DynLIS.CubeBlock.K9.cap (Piece.span (gridN n) (gridN n)) (2 * gridN n + 1) ≤ Λ ∧ DynLIS.CubeBlock.K9.grown (Piece.span (gridN n) (gridN n)) (2 * gridN n + 1) (4 * env.E + highN n) ≤ Λ) ∧
      DynLIS.CubeBlock.K9.cap (Piece.span (leafH n) (Y + 2 * n + T⟮side n⟯)) (2 * leafH n + 1) ≤ Λ ∧ DynLIS.CubeBlock.K9.grown (Piece.span (leafH n) (Y + 2 * n + T⟮side n⟯)) (2 * leafH n + 1) env.E ≤ Λ := by
  intro env
  dsimp only
  have par := (limits_size 1 0 hn).1
  have e : (env.E : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast par 5 (by norm_num)
  have t : (T⟮side n⟯ : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast par 4 (by norm_num)
  have g : (gridN n : ℤ) = 64 * (n + 2) := by unfold gridN; push_cast; ring
  have f : (leafH n : ℤ) = 1024 * (n + 2) := by unfold leafH; push_cast; ring
  have hh := highN_le n
  have y : (Y : ℤ) ≤ 24 * n := by exact_mod_cast hY
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (n : ℤ) + 2 := ⟨_, rfl⟩
  rw [← hx] at g f hh ⊢
  have x2 : x ≤ x ^ 2 := by nlinarith
  have x5 : 0 ≤ x ^ 5 := by have : 0 ≤ x := by omega
                            positivity
  obtain ⟨a, b⟩ := inside_le (P := Piece.span (gridN n) (gridN n)) (x := x) (p := 193) (c := 26624) (m := 2 * gridN n + 1) (k := 4 * env.E + highN n) (by omega) (span_nonneg _ _) (by norm_num)
    (by unfold Piece.span; rw [g]; omega) (by push_cast; rw [g]; omega) (by push_cast; linarith)
  obtain ⟨c, d⟩ := inside_le (P := Piece.span (leafH n) (Y + 2 * n + T⟮side n⟯)) (x := x) (p := 2587) (c := 512) (m := 2 * leafH n + 1) (k := env.E) (by omega) (span_nonneg _ _) (by norm_num)
    (by unfold Piece.span; push_cast at t ⊢; rw [f]; omega) (by push_cast; rw [f]; omega) (by linarith)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **All bounds of an epoch.** `m = E` phases; the state of a leaf has the index bound `X + 2 n + T`. The last two are for the strands of a capture and for the
private copy of a query (`LowK.saved`, `ask_low`): at most `4 E + highN n` changes. The insides of the indices are in `inside_bounds`. -/
theorem bounds {n Y : ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) (ws : List ℕ) : let env := Env.std n (side n) Y ws
    let Λ : ℤ := 2 ^ 64 * ((n : ℤ) + 2) ^ 5
    (gridN n : ℤ) ≤ Λ ∧ (leafH n : ℤ) ≤ Λ ∧ (termsN (leafH n) : ℤ) ≤ Λ ∧ (highN n + 2 * env.E : ℤ) ≤ Λ ∧ readN n ≤ Λ ∧ 2 * coordN n ≤ Λ ∧
      Piece.cap (highN n + env.E) (readN n) (coordN n) + 10 * env.E ≤ Λ ∧ waveN n env.E + 2 * gridN n ≤ Λ ∧ base (leafH n) (Y + 2 * n + T⟮side n⟯) ≤ Λ ∧ 2 * (leafH n : ℤ) + 2 ≤ Λ ∧
      (1 + 6 * (2 * n + 1) * n ^ 2 : ℤ) ≤ Λ ∧ 6 * coordN n ^ 3 + 2 ≤ Λ ∧ 6 * (2 * (leafH n : ℤ) + 2) ^ 3 + 2 ≤ Λ ∧
      (highN n + 2 * (4 * env.E + highN n) : ℤ) ≤ Λ ∧ Piece.cap (highN n + env.E) (readN n) (coordN n) + 10 * (4 * env.E + highN n) ≤ Λ := by
  intro env
  dsimp only
  have par := (limits_size 1 0 hn).1
  have e : (env.E : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast par 5 (by norm_num)
  have t : T⟮side n⟯ ≤ 2 ^ 9 * n := par 4 (by norm_num)
  have g : (gridN n : ℤ) = 64 * (n + 2) := by unfold gridN; push_cast; ring
  have f : (leafH n : ℤ) = 1024 * (n + 2) := by unfold leafH; push_cast; ring
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (n : ℤ) + 2 := ⟨_, rfl⟩
  have x3 : (3 : ℤ) ≤ x := by omega
  have hh : (highN n : ℤ) ≤ 24576 * x ^ 2 := hx ▸ highN_le n
  have r : readN n ≤ 2 ^ 44 * x ^ 5 := by
    refine (base_le (B := gridN n) le_rfl le_rfl (by unfold gridN; omega)).trans ?_
    rw [g, ← hx]
    have : 0 ≤ x ^ 5 := by positivity
    calc 10 ^ 4 * (64 * x) ^ 5 = 10737418240000 * x ^ 5 := by ring
      _ ≤ _ := by linarith
  have b : base (leafH n) (Y + 2 * n + T⟮side n⟯) ≤ 2 ^ 64 * x ^ 5 := by
    refine (base_le (B := leafH n) le_rfl (by unfold leafH; omega) (by unfold leafH; omega)).trans ?_
    rw [f, ← hx]
    have : 0 ≤ x ^ 5 := by positivity
    calc 10 ^ 4 * (1024 * x) ^ 5 = 11258999068426240000 * x ^ 5 := by ring
      _ ≤ _ := by linarith
  have p2 : x ≤ x ^ 2 := by nlinarith
  have p3 : x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
  have p5 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL : (2 : ℤ) ^ 64 * ((n : ℤ) + 2) ^ 5 = 2 ^ 64 * x ^ 5 := by rw [hx]
  have hn' : (n : ℤ) = x - 2 := by rw [hx]; ring
  have tm : (termsN (leafH n) : ℤ) ≤ 2 ^ 37 * x ^ 3 := by
    have a : (2 * (leafH n : ℤ) + 1) ≤ 2049 * x := by rw [f, ← hx]; linarith
    have a0 : (0 : ℤ) ≤ 2 * (leafH n : ℤ) + 1 := by have : (0 : ℤ) ≤ leafH n := Int.natCast_nonneg _; linarith
    have c := pow_le_pow_left₀ a0 a 3
    have : (termsN (leafH n) : ℤ) = 1 + 6 * (2 * (leafH n : ℤ) + 1) ^ 3 := by unfold termsN; push_cast; ring
    rw [this]
    have q : (2049 * x) ^ 3 = 8602523649 * x ^ 3 := by ring
    linarith
  have pt : (1 + 6 * (2 * n + 1) * n ^ 2 : ℤ) ≤ 13 * x ^ 3 := by
    have a : (n : ℤ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) (by omega) 2
    have c : (6 * (2 * n + 1) : ℤ) * n ^ 2 ≤ 12 * x * x ^ 2 := mul_le_mul (by linarith) a (by positivity) (by linarith)
    have q : 12 * x * x ^ 2 = 12 * x ^ 3 := by ring
    linarith
  rw [hL]
  have cp : Piece.cap (highN n + env.E) (readN n) (coordN n) = 3 * (highN n + env.E) + 4 * readN n + coordN n + 2 := by unfold Piece.cap Sel.Seed.bound; ring
  have co : coordN n = 128 * x + 2 := by unfold coordN; rw [g, hx]; ring
  have cc : coordN n ^ 3 ≤ 2146689 * x ^ 3 := by
    have a : coordN n ≤ 129 * x := by rw [co]; linarith
    have a0 : (0 : ℤ) ≤ coordN n := by rw [co]; linarith
    have c := pow_le_pow_left₀ a0 a 3
    have q : (129 * x) ^ 3 = 2146689 * x ^ 3 := by ring
    linarith
  have ll : (2 * (leafH n : ℤ) + 2) ^ 3 ≤ 8602523649 * x ^ 3 := by
    have a : 2 * (leafH n : ℤ) + 2 ≤ 2049 * x := by rw [f, ← hx]; linarith
    have a0 : (0 : ℤ) ≤ 2 * (leafH n : ℤ) + 2 := by rw [f, ← hx]; linarith
    have c := pow_le_pow_left₀ a0 a 3
    have q : (2049 * x) ^ 3 = 8602523649 * x ^ 3 := by ring
    linarith
  unfold waveN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | linarith | (rw [cp]; linarith) | (rw [cp, co]; linarith)

end RangeLIS.BelowHalf.Frame
