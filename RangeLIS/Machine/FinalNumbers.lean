import RangeLIS.Machine.SpaceFinal

/-!
# The numbers of the first theorem, without `ε`

`Final.IntervalLIS` gives bounds with `ε`, and the constant `C` in them depends on `ε`. The programs do not know `ε`, so the real numbers of a run cannot depend on it. Here they are, with
`Φ = Phi 153 n`, `L = (1000 + 2 a) · bits n B`, and **one constant `k` for everything** (it does not depend on `a` either):

* `prepN k L n = k · L (n + 1) Φ`: steps of preprocessing;
* `assignN k L n E = k · L (n / E + 1) Φ` and `queryN k L n E = k · L E Φ`: steps of every single operation with the period `E`;
* `pairsN k L n E = k · L (n + E + 1) Φ`: pairs in use, at every moment.

`explicit_run`: a run with these numbers, for **every** period `E` with `1 ≤ E ≤ n + 1` (no `α`, no `ε`).
`pairs_sq`: pairs, and so the steps of preprocessing (`prep_le_pairs`), are at most `D · L n²`, `D` depends on `k` only. `D` is enormous (at least `k · 2 ^ 103937`), since it covers `Φ` for all `n`;
so this does not give the word size of a machine with addresses. That comes from `Φ ≤ 2 ^ (153 (bits + 1))`, in `First.cells_fit` (`RamMain.lean`).
`interval_numbers`: all together, in the form of `Final.IntervalLIS`: one run has the bounds of the theorem for `ε`, and the two numbers that do not depend on `ε`.

`k` is at most `10 ^ 37`, by `programs_ok` and `SpaceNum.lean`. What it does NOT say: anything about more than `n ^ a` operations at one word size.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open V RangeLIS.Corridor
open Final (Op Each Correct answer Play bits cell listOf)

/-! ### The numbers -/

/-- Steps of preprocessing. -/
def prepN (k L n : ℕ) : ℕ := k * (L * ((n + 1) * Phi 153 n))
/-- Steps of an assignment, with the period `E`. -/
def assignN (k L n E : ℕ) : ℕ := k * (L * ((n / E + 1) * Phi 153 n))
/-- Steps of a query. -/
def queryN (k L n E : ℕ) : ℕ := k * (L * (E * Phi 153 n))
/-- Pairs in use at every moment. -/
def pairsN (k L n E : ℕ) : ℕ := k * between L n E

theorem slow_le {κ L x m y : ℕ} (hy : 1 ≤ y) (h : x ≤ m * y) : L * (κ * (x + 1)) ≤ (m + 1) * κ * (L * y) := by
  calc L * (κ * (x + 1)) ≤ L * (κ * ((m + 1) * y)) := by gcongr; rw [Nat.add_mul, Nat.one_mul]; omega
    _ = _ := by ring

/-- **A run by certificates with these times**, for every period. `κ` is the constant of the programs. -/
theorem explicit_cert (hS : BuildSafeStmt) (hA : AssignSafeStmt) (hQ : QuerySafeStmt) {Q : ℕ} (hQ' : Q ≤ 10 ^ 36) : ∃ κ : ℕ, κ ≤ 10 ^ 34 ∧ ∀ (a n B E : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s W : ℕ),
    W = 1000 + 2 * a → 1 ≤ E → E ≤ n + 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a →
    ∃ (σ : Setting) (es : List Final.Event), Sim.Matches σ ⟨W * bits n B, []⟩ ∧ σ.Room Q ∧ Big σ n B E s ∧
      Sim.EvPlay (W * bits n B) σ σ init prog (.pair (.num B) (.num E)) A policy (prepN (3 * κ) (W * bits n B) n) s es ∧
      Each (assignN (3 * κ) (W * bits n B) n E) (queryN (3 * κ) (W * bits n B) n E) es ∧ Correct answer A es := by
  obtain ⟨κ, bκ, hκ⟩ := programs_ok
  refine ⟨κ, bκ, fun a n B E A policy s W hW hE hE' hlen hn hB hpol hs => ?_⟩
  have hWL : W ≤ W * bits n B := Nat.le_mul_of_pos_right _ (by have := two_le_bits (B := B) hn; omega)
  obtain ⟨σ, m, eL, room, big⟩ := setting_ok (B := B) (κ := κ + Q) hW (by omega) hn hE hE' hs
  have R := hκ σ big.whole (big.slow.mono rfl) (room.mono (by omega))
  have cost := Worst.tradeoff corridor_good (by norm_num : 2 ≤ 149) A hlen hE (Wrap.fixed_val E n) (Wrap.fixed_cost E n)
  simp only [Nat.reduceAdd] at cost
  have hΦ := one_le_phi 153 n
  have three : ∀ {x y : ℕ}, 1 ≤ y → x ≤ 2 * y → σ.L * (κ * (x + 1)) ≤ 3 * κ * (W * bits n B * y) := fun h1 h2 => by rw [eL]; exact slow_le h1 h2
  obtain ⟨w, hw, ev⟩ := R.build E B A (big.fits_pos big.le) (fun y hy => big.fits_value (hB y hy)) (hS σ n B E s A big hlen hB) ((costs hlen big.pos big.le).1.trans big.steps)
  obtain ⟨es, r1, r2, r3⟩ := run_ok (t := assignN (3 * κ) (W * bits n B) n E) (q := queryN (3 * κ) (W * bits n B) n E) R big hlen hB hA hQ hpol (fun ops l r => ((cost ops).1 l r).1)
    (fun ops x v => three (Nat.mul_pos (Nat.succ_pos _) hΦ) (((cost ops).2.2.2.1 x v).trans (by omega)))
    (fun ops l r => three (Nat.mul_pos hE hΦ) (((cost ops).1 l r).2.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by have := (cost ops).2.1; omega))))
    s [] [] w (by simp) (fun o ho => by simp at ho) hw
  refine ⟨σ, es, m, room.mono (by omega), big, ⟨init_fits (by omega), prog_fits (by omega), ⟨m.fits _ (big.fits_value (by simp)), m.fits _ (big.fits_pos big.le)⟩, w, ?_, ?_⟩, r2, r3⟩
  · rw [init, tree_val]; exact ev.mono (three (Nat.mul_pos (Nat.succ_pos _) hΦ) ((cost []).2.2.1.trans (by omega)))
  · rw [prog, tree_val]; exact r1

attribute [local irreducible] init prog in
/-- **The run with its numbers.** One constant `k`, for every `a` and every period `E`. -/
theorem explicit_run : ∃ k : ℕ, k ≤ 10 ^ 37 ∧ ∀ (a n B E : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s L : ℕ), L = (1000 + 2 * a) * bits n B → 1 ≤ E → E ≤ n + 1 →
    A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a →
    ∃ es, Play L [] [] init prog (.pair (.num B) (.num E)) A policy (prepN k L n) (pairsN k L n E) s es ∧ Each (assignN k L n E) (queryN k L n E) es ∧ Correct answer A es := by
  obtain ⟨c, Q, bc, bQ, hP⟩ := Space.spacePart.for_programs
  obtain ⟨κ, bκ, h⟩ := explicit_cert buildSafe assignSafe querySafe bQ
  obtain ⟨P, eP⟩ : ∃ P, P = init.pairs + prog.pairs := ⟨_, rfl⟩
  obtain ⟨k, ek⟩ : ∃ k, k = c + 9 * κ + P + 4 := ⟨_, rfl⟩
  have b1 := Space.init_small
  have b2 := Space.prog_small
  have bk : k ≤ 10 ^ 37 := by omega
  refine ⟨k, bk, fun a n B E A policy s L hL hE hE' hlen hn hB hpol hs => ?_⟩
  obtain ⟨σ, es, m, room, big, play, each, right⟩ := h a n B E A policy s _ rfl hE hE' hlen hn hB hpol hs
  rw [← hL] at m play each
  have hΦ := one_le_phi 153 n
  have L1 : 1 ≤ L := by rw [hL]; exact Nat.mul_pos (by omega) (by have := two_le_bits (B := B) hn; omega)
  obtain ⟨X, eX⟩ : ∃ X, X = between L n E := ⟨_, rfl⟩
  have X1 : n + E + 1 ≤ X := by rw [eX]; exact (Nat.le_mul_of_pos_right _ hΦ).trans (Nat.le_mul_of_pos_left _ L1)
  -- each of the times is below `3 κ X`
  have part : ∀ {x : ℕ}, x ≤ n + E + 1 → 3 * κ * (L * (x * Phi 153 n)) ≤ 3 * κ * X := fun h => by rw [eX]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
  have t0 : prepN (3 * κ) L n ≤ 3 * κ * X := part (by omega)
  have t1 : assignN (3 * κ) L n E ≤ 3 * κ * X := part (by have := Nat.div_le_self n E; omega)
  have t2 : queryN (3 * κ) L n E ≤ 3 * κ * X := part (by omega)
  have short : ∀ e ∈ es, e.time ≤ 3 * κ * X := fun e he => by have h := each e he; split at h <;> omega
  have e1 : k * X = c * X + 3 * (3 * κ * X) + P * X + 4 * X := by rw [ek]; ring
  have e2 : P ≤ P * X := Nat.le_mul_of_pos_right _ (by omega)
  have e3 := input_pairs A
  have run : Play L [] [] init prog (.pair (.num B) (.num E)) A policy (prepN (3 * κ) L n) (pairsN k L n E) s es := by
    refine play_of_space hP m room big hlen hB hpol play short ?_ ?_
    · rw [pairsN, ← eX]; omega
    · rw [pairsN, ← eX, ← eP]; simp only [Final.Tree.pairs]; omega
  have more : ∀ x : ℕ, 3 * κ * x ≤ k * x := fun x => Nat.mul_le_mul_right _ (by omega)
  exact ⟨es, play_mono run (more _), fun e he => (each e he).trans (by split; exacts [more _, more _]), right⟩

/-! ### Their size -/

/-- The bound for the pairs is above all times. -/
theorem le_pairsN (k L : ℕ) {n E x : ℕ} (h : x ≤ n + E + 1) : k * (L * (x * Phi 153 n)) ≤ pairsN k L n E :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))

theorem prep_le_pairs (k L n E : ℕ) : prepN k L n ≤ pairsN k L n E := le_pairsN k L (by omega)

/-- **Without `ε`**: at most `D · L n²`, for every word size `L`. -/
theorem pairs_sq (k : ℕ) : ∃ D : ℕ, ∀ L n E : ℕ, 1 ≤ n → E ≤ n + 1 → pairsN k L n E ≤ D * (L * n ^ 2) := by
  obtain ⟨K, -, hK⟩ := phi_subpoly 153 one_pos
  obtain ⟨K', hK'⟩ := exists_nat_ge K
  refine ⟨8 * k * K', fun L n E hn hE => ?_⟩
  have hΦ : Phi 153 n ≤ K' * (n + 1) := by
    have h := (hK n).trans (mul_le_mul_of_nonneg_right hK' (by positivity))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  calc k * (L * ((n + E + 1) * Phi 153 n)) ≤ k * (L * (4 * n * (K' * (2 * n)))) := by
        gcongr
        · omega
        · exact hΦ.trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

/-- From a bound `x Φ` with `x ≤ 4 (n + 1)^e` to `⌊n^(e + ε) b⌋`. -/
theorem rate {k n W β x C : ℕ} {K e ε : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ e) (h1 : e ≤ 1) (hε : 0 < ε) (hK : (Phi 153 n : ℝ) ≤ K * ((n : ℝ) + 1) ^ ε) (hx : (x : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ e)
    {D : ℕ} (hD : 4 * k * K * 2 ^ (1 + ε) ≤ D) (hC : W * D ≤ C) : k * (W * β * (x * Phi 153 n)) ≤ ⌊(n : ℝ) ^ (e + ε) * (C * β : ℕ)⌋₊ := by
  have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : ((n : ℝ) + 1) ^ e * ((n : ℝ) + 1) ^ ε = ((n : ℝ) + 1) ^ (e + ε) := (Real.rpow_add p _ _).symm
  have K0 : 0 ≤ K := by
    by_contra c
    have : (0 : ℝ) ≤ Phi 153 n := Nat.cast_nonneg _
    have := mul_neg_of_neg_of_pos (not_le.1 c) (Real.rpow_pos_of_pos p ε)
    linarith
  refine absorb hC ?_
  rw [Nat.cast_mul, Nat.cast_mul (W * β), Nat.cast_mul x]
  calc (k : ℝ) * ((W * β : ℕ) * (x * (Phi 153 n : ℝ))) ≤ k * ((W * β : ℕ) * (4 * ((n : ℝ) + 1) ^ e * (K * ((n : ℝ) + 1) ^ ε))) := by gcongr
    _ = (W * β : ℕ) * (4 * k * K * ((n : ℝ) + 1) ^ (e + ε)) := by rw [← h2]; ring
    _ ≤ (W * β : ℕ) * (4 * k * K * (2 ^ (1 + ε) * (n : ℝ) ^ (e + ε))) := by gcongr; exact succ_rpow hn (by linarith) (by linarith)
    _ = (W * β : ℕ) * (4 * k * K * 2 ^ (1 + ε) * (n : ℝ) ^ (e + ε)) := by ring
    _ ≤ _ := by gcongr

/-- **All bounds of the theorem for `ε`**, from the numbers without `ε`. `W` is the constant of the word size. -/
theorem rates (k W : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℕ, ∀ (α : ℝ) (n β : ℕ), 0 ≤ α → α ≤ 1 → 1 ≤ n → let E := ⌈((n : ℝ) + 1) ^ α⌉₊
    pairsN k (W * β) n E ≤ ⌊(n : ℝ) ^ (1 + ε) * (C * β : ℕ)⌋₊ ∧ assignN k (W * β) n E ≤ ⌊(n : ℝ) ^ (1 - α + ε) * (C * β : ℕ)⌋₊ ∧
      queryN k (W * β) n E ≤ ⌊(n : ℝ) ^ (α + ε) * (C * β : ℕ)⌋₊ := by
  obtain ⟨K, -, hK⟩ := phi_subpoly 153 hε
  obtain ⟨D, hD⟩ := exists_nat_ge (4 * k * K * 2 ^ (1 + ε))
  refine ⟨W * D, fun α n β h0 h1 hn => ?_⟩
  intro E
  have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have p1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have E1 : ((n : ℝ) + 1) ^ α ≤ E := Nat.le_ceil _
  have E2 : (E : ℝ) ≤ ((n : ℝ) + 1) ^ α + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have E3 : 1 ≤ ((n : ℝ) + 1) ^ α := Real.one_le_rpow p1 h0
  have E0 : E ≤ n + 1 := period_le h1
  have E4 : (E : ℝ) ≤ n + 1 := by exact_mod_cast E0
  refine ⟨rate hn zero_le_one le_rfl hε (hK n) ?_ hD le_rfl, rate hn (by linarith) (by linarith) hε (hK n) ?_ hD le_rfl, rate hn h0 h1 hε (hK n) (by linarith) hD le_rfl⟩
  · rw [Real.rpow_one]; push_cast; linarith
  · have h8 : ((n / E : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - α) := by
      rw [Real.rpow_sub p, Real.rpow_one]
      exact Nat.cast_div_le.trans (div_le_div₀ p.le (by linarith) (by linarith) E1)
    have h9 : 1 ≤ ((n : ℝ) + 1) ^ (1 - α) := Real.one_le_rpow p1 (by linarith)
    rw [Nat.cast_add, Nat.cast_one]; linarith

/-- **All together, in the form of `Final.IntervalLIS`.** The run has preprocessing `prepN` and at most `pairsN` pairs in use; these numbers do not depend on `ε`, and they are below `N`. -/
theorem interval_numbers : ∃ (init prog : Final.Tree) (k D : ℕ), (∀ L n E : ℕ, 1 ≤ n → E ≤ n + 1 → prepN k L n ≤ pairsN k L n E ∧ pairsN k L n E ≤ D * (L * n ^ 2)) ∧
    ∀ (a : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℕ, ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a →
    let L := (1000 + 2 * a) * bits n B
    let E := ⌈((n : ℝ) + 1) ^ α⌉₊
    let b := C * bits n B
    E ≤ n + 1 ∧ pairsN k L n E ≤ ⌊(n : ℝ) ^ (1 + ε) * b⌋₊ ∧
    ∃ es, Play L [] [] init prog (.pair (.num B) (.num E)) A policy (prepN k L n) (pairsN k L n E) s es ∧
      Each ⌊(n : ℝ) ^ (1 - α + ε) * b⌋₊ ⌊(n : ℝ) ^ (α + ε) * b⌋₊ es ∧ Correct answer A es := by
  obtain ⟨k, -, h⟩ := explicit_run
  obtain ⟨D, hD⟩ := pairs_sq k
  refine ⟨init, prog, k, D, fun L n E hn hE => ⟨prep_le_pairs k L n E, hD L n E hn hE⟩, fun a ε hε => ?_⟩
  obtain ⟨C, hC⟩ := rates k (1000 + 2 * a) hε
  refine ⟨C, fun α n B A policy s h0 h1 hlen hn hB hpol hs => ?_⟩
  intro L E b
  obtain ⟨c1, c2, c3⟩ := hC α n (bits n B) h0 h1 hn
  obtain ⟨es, play, each, right⟩ := h a n B E A policy s L rfl period_pos (period_le h1) hlen hn hB hpol hs
  exact ⟨period_le h1, c1, es, play, fun e he => (each e he).trans (by split; exacts [c2, c3]), right⟩

end RangeLIS.Machine.Top
