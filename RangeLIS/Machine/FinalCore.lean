import RangeLIS.Machine.FinalRun
import RangeLIS.Headline.CorridorWorst

/-!
# The run of the final theorem, with its times, before space is counted

* `machT L D₀ n e = ⌊L D₀ n^e⌋`: the bound for the steps of the machine that comes out of `CorridorWorst` for an operation with the exponent `e`.
* `core`: from the three statements about `Safe`: for all `a`, `ε` and every constant `Q ≤ 10 ^ 36` there is `D₀` such that for every input in range there is a run by certificates (`Sim.EvPlay`) of
  `init`, `prog` on words of `W · bits` bits, `W = 1000 + 2 a`, with all answers right and all times below `machT`; and its setting satisfies `Big`, `Room Q`.
* `ops_pairs`, `start_pairs`: the pairs made in an operation, and those at the start and in preprocessing, are below `L D n^(1 + ε)`; with `absorb` this is below the `N` of the theorem.

`FinalTime.lean` and `FinalSpace.lean` make the two theorems from this.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open V RangeLIS.Corridor
open Final (Op Each Correct answer bits cell listOf)

/-! ### The constants -/

/-- The input has at most two pairs for each cell. -/
theorem input_pairs : ∀ A : List (Option ℤ), (listOf (A.map cell)).pairs ≤ 2 * A.length
  | [] => le_rfl
  | v :: A => by
    have h := input_pairs A
    have h' : (cell v).pairs ≤ 1 := by cases v <;> simp [cell, Final.Tree.pairs]
    simp only [List.map_cons, listOf, Final.Tree.pairs, List.length_cons]
    omega

/-- One operation: from counted steps to `L D₀ n^e`. `K'` is above `|K| 2^(1 + ε)`. -/
theorem machine_time {n κ L c K' : ℕ} {K e ε : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ e) (h1 : e ≤ 1 + ε) (hK : |K| * 2 ^ (1 + ε) ≤ K') (h : (c : ℝ) ≤ K * ((n : ℝ) + 1) ^ e) :
    ((L * (κ * (c + 1)) : ℕ) : ℝ) ≤ L * ((κ * (K' + 1) : ℕ) * (n : ℝ) ^ e) := by
  have h2 := one_le_rpow hn h0
  have h3 : (c : ℝ) ≤ K' * (n : ℝ) ^ e := by
    calc (c : ℝ) ≤ |K| * ((n : ℝ) + 1) ^ e := h.trans (by gcongr; exact le_abs_self K)
      _ ≤ |K| * (2 ^ (1 + ε) * (n : ℝ) ^ e) := by gcongr; exact succ_rpow hn h0 h1
      _ = |K| * 2 ^ (1 + ε) * (n : ℝ) ^ e := by ring
      _ ≤ _ := by gcongr
  push_cast
  calc (L : ℝ) * (κ * (c + 1)) ≤ L * (κ * (K' * (n : ℝ) ^ e + (n : ℝ) ^ e)) := by gcongr
    _ = _ := by ring

theorem period_le {n : ℕ} {α : ℝ} (h1 : α ≤ 1) : ⌈((n : ℝ) + 1) ^ α⌉₊ ≤ n + 1 := by
  refine Nat.ceil_le.2 ?_
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  push_cast
  exact (Real.rpow_le_rpow_of_exponent_le this h1).trans_eq (Real.rpow_one _)

theorem period_pos {n : ℕ} {α : ℝ} : 1 ≤ ⌈((n : ℝ) + 1) ^ α⌉₊ := Nat.ceil_pos.2 (by positivity)

/-- **The setting for the machine of the theorem**, for every input that it allows. The constant `κ` of the programs only has to be far below `2 ^ L`. -/
theorem setting_ok {κ a W n B E s : ℕ} (hW : W = 1000 + 2 * a) (hκ : κ + 1 ≤ 2 ^ 125) (hn : 1 ≤ n) (hE : 1 ≤ E) (hE' : E ≤ n + 1) (hs : s ≤ n ^ a) :
    ∃ σ : Setting, Sim.Matches σ ⟨W * bits n B, []⟩ ∧ σ.L = W * bits n B ∧ σ.Room κ ∧ Big σ n B E s := by
  have h2 := two_le_bits (B := B) hn
  have hL : 2 * W ≤ W * bits n B := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left W h2
  obtain ⟨m, hm⟩ : ∃ m, m = W * bits n B / 8 := ⟨_, rfl⟩
  have h3 : m < 2 ^ m := Nat.lt_two_pow_self
  have hκ' : κ + 1 ≤ 2 ^ m := hκ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQ : (κ + 1) * (W * bits n B) ≤ 2 ^ (W * bits n B / 2 - 1) := by
    calc (κ + 1) * (W * bits n B) ≤ 2 ^ m * 2 ^ (m + 3) := Nat.mul_le_mul hκ' (by rw [pow_add]; omega)
      _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨σ, m1, m2, m3, m4, m5⟩ := Sim.exists_matches ⟨W * bits n B, []⟩ (show 1024 ≤ W * bits n B by omega) (2 ^ (W * bits n B / 2)) 4 κ Nat.one_le_two_pow le_rfl
    (show 16 * 4 + 4 ≤ W * bits n B by omega) hQ
  have e : σ.L = W * bits n B := m1.word
  exact ⟨σ, m1, e, m5, m2, m4, by rw [m3, e], hn, hE, hE', by rw [m3]; exact room_ok a (by omega) hn hs⟩

/-- The bound for the steps of the machine for an operation with the exponent `e`. -/
noncomputable def machT (L D₀ n : ℕ) (e : ℝ) : ℕ := ⌊(L : ℝ) * (D₀ * (n : ℝ) ^ e)⌋₊

theorem machT_real (L D₀ n : ℕ) (e : ℝ) : (machT L D₀ n e : ℝ) ≤ L * (D₀ * (n : ℝ) ^ e) :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

theorem machT_mono (L D₀ : ℕ) {n : ℕ} {e e' : ℝ} (hn : 1 ≤ n) (h : e ≤ e') : machT L D₀ n e ≤ machT L D₀ n e' := by
  have : (n : ℝ) ^ e ≤ (n : ℝ) ^ e' := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h
  exact Nat.floor_le_floor (by gcongr)

/-- It is below the bound of the theorem. -/
theorem machT_le {n W C β D₀ D : ℕ} {e : ℝ} (hC : W * D ≤ C) (hD₀ : D₀ ≤ D) : machT (W * β) D₀ n e ≤ ⌊(n : ℝ) ^ e * (C * β : ℕ)⌋₊ := by
  have p : (0 : ℝ) ≤ (n : ℝ) ^ e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact absorb hC ((machT_real _ _ _ _).trans (by gcongr))

/-- The pairs that an operation makes. -/
theorem ops_pairs {L D₀ n : ℕ} {ε : ℝ} (hL : 1 ≤ L) (hn : 1 ≤ n) (h0 : 0 ≤ 1 + ε) :
    3 * (machT L D₀ n (1 + ε) : ℝ) + 4 ≤ L * ((3 * D₀ + 4) * (n : ℝ) ^ (1 + ε)) := by
  have f := machT_real L D₀ n (1 + ε)
  have h : 1 ≤ (L : ℝ) * (n : ℝ) ^ (1 + ε) := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hL) (one_le_rpow hn h0)
  linarith [show (L : ℝ) * ((3 * D₀ + 4) * (n : ℝ) ^ (1 + ε)) = 3 * (L * (D₀ * (n : ℝ) ^ (1 + ε))) + 4 * (L * (n : ℝ) ^ (1 + ε)) by ring]

/-- The programs and the input. -/
noncomputable def startP (A : List (Option ℤ)) (B E : ℕ) : ℕ := init.pairs + prog.pairs + (Final.Tree.pair (listOf (A.map cell)) (.pair (.num B) (.num E))).pairs

/-- The pairs at the start and those that preprocessing makes. -/
theorem start_pairs {L D₀ n B E : ℕ} {ε : ℝ} {A : List (Option ℤ)} (hL : 1 ≤ L) (hn : 1 ≤ n) (hA : A.length = n) (hε : 0 < ε) :
    (startP A B E : ℝ) + 3 * (machT L D₀ n (1 + ε) : ℝ) ≤ L * ((3 * D₀ + (init.pairs + prog.pairs : ℕ) + 4) * (n : ℝ) ^ (1 + ε)) := by
  have f := machT_real L D₀ n (1 + ε)
  have g : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have g1 := one_le_rpow hn (by linarith : 0 ≤ 1 + ε)
  have h2 : startP A B E ≤ init.pairs + prog.pairs + 2 * n + 2 := by
    have := input_pairs A
    simp only [startP, Final.Tree.pairs]; omega
  have h3 : (startP A B E : ℝ) ≤ (init.pairs + prog.pairs : ℕ) + 2 * n + 2 := by exact_mod_cast h2
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  generalize init.pairs + prog.pairs = P at *
  generalize (n : ℝ) ^ (1 + ε) = X at *
  have h5 : X ≤ L * X := le_mul_of_one_le_left (by linarith) L1
  have h6 : (P : ℝ) * 1 ≤ P * (L * X) := by gcongr; linarith
  linarith [show (L : ℝ) * ((3 * D₀ + P + 4) * X) = 3 * (L * (D₀ * X)) + P * (L * X) + 4 * (L * X) by ring]

theorem evRun_length {σ : Setting} {p : V} {policy : List ℤ → Op} : ∀ {s : ℕ} {d : V} {seen : List ℤ} {es : List Final.Event}, Sim.EvRun σ p policy s d seen es → es.length = s
  | 0, _, _, _, e => by rw [show _ = [] from e]; rfl
  | s + 1, _, _, _, ⟨_, _, _, _, _, e, h⟩ => by rw [e, List.length_cons, evRun_length h]

/-- **The run.** The programs and the word size do not depend on `ε`. -/
theorem core (hS : BuildSafeStmt) (hA : AssignSafeStmt) (hQ : QuerySafeStmt) {Q a W : ℕ} (hQ' : Q ≤ 10 ^ 36) (hW : W = 1000 + 2 * a) {ε : ℝ} (hε : 0 < ε) : ∃ D₀ : ℕ,
    ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ), 0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) →
      (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a → ∃ (σ : Setting) (es : List Final.Event), Sim.Matches σ ⟨W * bits n B, []⟩ ∧ σ.Room Q ∧ Big σ n B ⌈((n : ℝ) + 1) ^ α⌉₊ s ∧
        Sim.EvPlay (W * bits n B) σ σ init prog (.pair (.num B) (.num ⌈((n : ℝ) + 1) ^ α⌉₊)) A policy (machT (W * bits n B) D₀ n (1 + ε)) s es ∧
        Each (machT (W * bits n B) D₀ n (1 - α + ε)) (machT (W * bits n B) D₀ n (α + ε)) es ∧ Correct answer A es := by
  obtain ⟨κ, bκ, hκ⟩ := programs_ok
  obtain ⟨K, hK⟩ := Headline.CorridorWorst.2.2 ε hε
  obtain ⟨K', hK'⟩ := exists_nat_ge (|K| * 2 ^ (1 + ε))
  refine ⟨κ * (K' + 1), fun α n B A policy s h0 h1 hlen hn hB hpol hs => ?_⟩
  obtain ⟨E, eE⟩ : ∃ E, E = ⌈((n : ℝ) + 1) ^ α⌉₊ := ⟨_, rfl⟩
  rw [← eE]
  have hWL : W ≤ W * bits n B := Nat.le_mul_of_pos_right _ (by have := two_le_bits (B := B) hn; omega)
  obtain ⟨σ, m, eL, room, big⟩ := setting_ok (B := B) (κ := κ + Q) hW (by omega) hn (eE ▸ period_pos) (eE ▸ period_le h1) hs
  have R := hκ σ big.whole (big.slow.mono rfl) (room.mono (by omega))
  obtain ⟨k0, kops⟩ := hK α h0 h1 A n E hlen eE
  have hcost := costs hlen big.pos big.le
  have mt : ∀ {c : ℕ} {e : ℝ}, 0 ≤ e → e ≤ 1 + ε → (c : ℝ) ≤ K * ((n : ℝ) + 1) ^ e → σ.L * (κ * (c + 1)) ≤ machT (W * bits n B) (κ * (K' + 1)) n e := fun g0 g1 h => by
    rw [eL]; exact Nat.le_floor (machine_time hn g0 g1 hK' h)
  obtain ⟨w, hw, ev⟩ := R.build E B A (big.fits_pos big.le) (fun y hy => big.fits_value (hB y hy)) (hS σ n B E s A big hlen hB) (hcost.1.trans big.steps)
  obtain ⟨es, r1, r2, r3⟩ := run_ok R big hlen hB hA hQ hpol (fun ops l r => ((kops ops).1 l r).1)
    (fun ops x v => mt (by linarith) (by linarith) ((kops ops).2.1 x v)) (fun ops l r => mt (by linarith) (by linarith) ((kops ops).1 l r).2)
    s [] [] w (by simp) (fun o ho => by simp at ho) hw
  refine ⟨σ, es, m, room.mono (by omega), big, ⟨init_fits (by omega), prog_fits (by omega), ⟨m.fits _ (big.fits_value (by simp)), m.fits _ (big.fits_pos big.le)⟩, w, ?_, ?_⟩, r2, r3⟩
  · rw [init, tree_val]; exact ev.mono (mt (by linarith) le_rfl k0)
  · rw [prog, tree_val]; exact r1

end RangeLIS.Machine.Top
