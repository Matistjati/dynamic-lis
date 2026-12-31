import RangeLIS.Machine.RamStatement
import RangeLIS.Machine.RcMain
import RangeLIS.Machine.RamTable
import RangeLIS.Machine.FinalNumbers

/-!
# The first theorem on the word RAM

`Ram.intervalLIS : Ram.IntervalLIS`, without hypotheses: the run of `Top.explicit_run` (`FinalNumbers.lean`), executed by the RAM program `First.program` (`Rc.ram_play`, `RcMain.lean`), which
writes the table `First.tab` of the two programs into its memory (`RamTable.lean`).

The word size. The theorem gives the RAM the words of the heap machine, `(1000 + 2 a) · bits` bits, and the addresses must be words too. The program uses at most `D (n + pairs + 1)` cells, where `pairs`
is the number of pairs in use without `ε`; all constants in it are bounded by numerals, so this is less than `2 ^ w` (`cells_fit`). The bound of the theorem for the memory, which depends on `ε`, is larger
(`RamCells.lean`).

`First.program_words`: the same for any longer words, and with the name of the program; `Ram.intervalLIS_words`: without this name.

What the theorem does NOT say: how large `C` is; anything about more than `n ^ a` operations at one word size.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.First

open RangeLIS.Final (Tree Op Event answer Correct Each bits)
open RangeLIS.Machine.Top (prepN assignN queryN pairsN between)
open RangeLIS.Corridor (Phi)

variable {D : ℕ} {es : List Event}

/-! ### Events -/

/-- The same events, with the times of the RAM. -/
def slow (D : ℕ) (e : Event) : Event := { e with time := D * (e.time + 1) }

theorem correct {ans : List (Option ℤ) → Op → ℕ} : ∀ {es : List Event} {A : List (Option ℤ)}, Correct ans A es → Correct ans A (es.map (slow D))
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, correct h.2⟩

theorem each {t q t' q' : ℕ} (h : Each t q es) (ht : D * (t + 1) ≤ t') (hq : D * (q + 1) ≤ q') : Each t' q' (es.map (slow D)) := by
  intro e he
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
  have := h e he'
  change D * (e.time + 1) ≤ if e.op.isAssign = true then t' else q'
  cases ha : e.op.isAssign with
  | true => rw [ha] at this; exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ this)).trans ht
  | false => rw [ha] at this; exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ this)).trans hq

/-! ### Numbers -/

theorem op_fits {n B L : ℕ} (hL : 1 ≤ L) (h : n + B < 2 ^ L) {q : Op} (ok : q.Ok n B) : q.tree.Fits L := by
  have h1 : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  cases q with
  | query l r =>
    obtain ⟨h2, h3⟩ : l ≤ n ∧ r < n := ok
    exact ⟨by simpa [Tree.Fits] using h1, by simp only [Tree.Fits, Int.natAbs_natCast]; omega, by simp only [Tree.Fits, Int.natAbs_natCast]; omega⟩
  | assign x v =>
    cases v with
    | none =>
      have h2 : x < n := ok
      exact ⟨by simp [Tree.Fits], by simp only [Tree.Fits, Int.natAbs_natCast]; omega, by simp [Tree.Fits, Final.cell]⟩
    | some v =>
      obtain ⟨h2, h3⟩ : x < n ∧ |v| ≤ B := ok
      have h4 := Int.abs_eq_natAbs v
      exact ⟨by simp [Tree.Fits], by simp only [Tree.Fits, Int.natAbs_natCast]; omega, by simp only [Tree.Fits]; omega, by simp [Tree.Fits]⟩

/-- **All addresses are words**, of the same size as the numbers of the program. -/
theorem cells_fit {a n B E D k : ℕ} (hn : 1 ≤ n) (hE : E ≤ n + 1) (hD : D ≤ 2 ^ 50) (hk : k ≤ 10 ^ 37) :
    D * (n + pairsN k ((1000 + 2 * a) * bits n B) n E + 1) < 2 ^ ((1000 + 2 * a) * bits n B) := by
  have h1 := Machine.Top.lt_pow_bits n B
  have h2 := Machine.Top.two_le_bits (B := B) hn
  have h3 := Machine.Top.phi_bits 153 (n := n) (B := B)
  have h4 : 1000 + 2 * a ≤ 2 ^ (10 + a) := by
    have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_add]; omega
  have h5 : bits n B ≤ 2 ^ bits n B := Nat.lt_two_pow_self.le
  have h6 : k ≤ 2 ^ 123 := hk.trans (by norm_num)
  unfold pairsN between
  generalize bits n B = β at *
  obtain ⟨T, eT⟩ : ∃ T, T = 10 + a + β + (β + 1) + 153 * (β + 1) + 123 := ⟨_, rfl⟩
  have p : k * ((1000 + 2 * a) * β * ((n + E + 1) * Phi 153 n)) ≤ 2 ^ T := by
    calc _ ≤ 2 ^ 123 * (2 ^ (10 + a) * 2 ^ β * (2 ^ (β + 1) * 2 ^ (153 * (β + 1)))) := by
          gcongr
          rw [pow_succ]; omega
      _ = _ := by rw [eT]; simp only [pow_add]; ring
  have q : n + 1 ≤ 2 ^ T := (by omega : n + 1 ≤ 2 ^ β).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize k * ((1000 + 2 * a) * β * ((n + E + 1) * Phi 153 n)) = m at *
  calc D * (n + m + 1) ≤ 2 ^ 50 * (2 * 2 ^ T) := Nat.mul_le_mul hD (by omega)
    _ = 2 ^ (51 + T) := by rw [pow_add]; ring
    _ < 2 ^ ((1000 + 2 * a) * β) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- The constant of the simulation goes into `C`. -/
theorem grow {D C n β j m : ℕ} {e : ℝ} (hn : 1 ≤ n) (he : 0 ≤ e) (hβ : 1 ≤ β) (hj : (j : ℝ) ≤ (n : ℝ) ^ e) (hm : m ≤ ⌊(n : ℝ) ^ e * (C * β : ℕ)⌋₊) :
    D * (j + m + 1) ≤ ⌊(n : ℝ) ^ e * (D * (C + 2) * β : ℕ)⌋₊ := by
  have h1 := Machine.Top.one_le_rpow hn he
  have h2 := (Nat.cast_le (α := ℝ).2 hm).trans (Nat.floor_le (by positivity))
  have h3 : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  generalize (n : ℝ) ^ e = X at *
  refine Nat.le_floor ?_
  push_cast at h2 ⊢
  have h4 : (j : ℝ) + m + 1 ≤ X * ((C + 2) * β) := by nlinarith
  calc (D : ℝ) * (j + m + 1) ≤ D * (X * ((C + 2) * β)) := by gcongr
    _ = _ := by ring

/-- **The program**: a constant list of instructions. -/
noncomputable def program : Program := Rc.ram tab.heap (.ptr initAt) (.ptr progAt) true

theorem program_eq : Rc.ram tab.heap (.ptr initAt) (.ptr progAt) true = program := rfl

attribute [local irreducible] Machine.Top.init Machine.Top.prog program tab in
/-- **The deterministic range-LIS structure on a word RAM**, also for longer words: `w` is any number that is at least `L = (1000 + 2 a) · bits`. The program is told `L`, not `w`. -/
theorem program_words : ∀ (a : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℕ,
    ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s w : ℕ),
    0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a → (1000 + 2 * a) * bits n B ≤ w →
    let b := C * bits n B
    let N := ⌊(n : ℝ) ^ (1 + ε) * b⌋₊
    ∃ es, Play ⟨w, N⟩ program ((1000 + 2 * a) * bits n B) [] A B ⌈((n : ℝ) + 1) ^ α⌉₊ policy N s es ∧
      Each ⌊(n : ℝ) ^ (1 - α + ε) * b⌋₊ ⌊(n : ℝ) ^ (α + ε) * b⌋₊ es ∧ Correct answer A es := by
  obtain ⟨k, bk, h⟩ := Machine.Top.explicit_run
  obtain ⟨D, bD, ram⟩ := Rc.ram_play table true
  have bD : D ≤ 2 ^ 50 := bD.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 113 tab_size) 13000).trans (by norm_num))
  rw [program_eq] at ram
  generalize program = P at ram ⊢
  intro a ε hε
  obtain ⟨C, hC⟩ := Machine.Top.rates k (1000 + 2 * a) hε
  refine ⟨D * (C + 2), fun α n B A policy s w a0 a1 hA hn hy ok hs hw => ?_⟩
  obtain ⟨es, play, ea, co⟩ := h a n B ⌈((n : ℝ) + 1) ^ α⌉₊ A policy s _ rfl Machine.Top.period_pos (Machine.Top.period_le a1) hA hn hy ok hs
  obtain ⟨c1, c2, c3⟩ := hC α n (bits n B) a0 a1 hn
  have hb := Machine.Top.two_le_bits (B := B) hn
  have nb := Machine.Top.lt_pow_bits n B
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w4 : 4 ≤ (1000 + 2 * a) * bits n B := le_trans (show 4 ≤ (1000 + 2 * a) * 1 by omega) (Nat.mul_le_mul_left _ (by omega))
  have W1 : bits n B ≤ (1000 + 2 * a) * bits n B := Nat.le_mul_of_pos_left _ (by omega)
  have le : 2 ^ bits n B ≤ 2 ^ ((1000 + 2 * a) * bits n B) := Nat.pow_le_pow_right (by norm_num) W1
  have hX : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using Real.rpow_le_rpow_of_exponent_le n1 (show 1 ≤ 1 + ε by linarith)
  have g := grow (D := D) (j := n) hn (by linarith) (by omega) hX c1
  have g1 := grow (D := D) (j := 0) hn (by linarith) (by omega) (by simp; positivity) c2
  have g2 := grow (D := D) (j := 0) hn (by linarith) (by omega) (by simp; positivity) c3
  have pp := Machine.Top.prep_le_pairs k ((1000 + 2 * a) * bits n B) n ⌈((n : ℝ) + 1) ^ α⌉₊
  have fit := cells_fit (a := a) (B := B) (D := D) hn (Machine.Top.period_le a1) bD bk
  have p1 := Machine.Top.period_le (n := n) a1
  generalize (1000 + 2 * a) * bits n B = L at *
  have le' : 2 ^ L ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  generalize ⌈((n : ℝ) + 1) ^ α⌉₊ = E at *
  have play : Final.Play L [] [] Machine.Top.init Machine.Top.prog (Rc.param true B E) A policy (prepN k L n) (pairsN k L n E) s es := play
  have run := ram ⟨w, D * (n + pairsN k L n E + 1)⟩ L (pairsN k L n E) (prepN k L n) s B E [] [] A policy es play List.prefix_rfl (show 4 ≤ w by omega) hw (fit.trans_le le') (by simp [hA]) (by simp)
    (fun v hv => by have := hy v hv; have := Int.abs_eq_natAbs v; omega) (show B < 2 ^ w by omega) (show E < 2 ^ w by omega) fun seen => op_fits (by omega) (by omega) (ok seen)
  exact ⟨_, run.cells g (le_trans (Nat.mul_le_mul_left _ (by omega)) g), each ea (by simpa using g1) (by simpa using g2), correct co⟩

/-- `program_words` without the name of the program. -/
theorem _root_.RangeLIS.Ram.intervalLIS_words : ∃ P : Program, ∀ (a : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℕ,
    ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s w : ℕ),
    0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a → (1000 + 2 * a) * bits n B ≤ w →
    let b := C * bits n B
    let N := ⌊(n : ℝ) ^ (1 + ε) * b⌋₊
    ∃ es, Play ⟨w, N⟩ P ((1000 + 2 * a) * bits n B) [] A B ⌈((n : ℝ) + 1) ^ α⌉₊ policy N s es ∧
      Each ⌊(n : ℝ) ^ (1 - α + ε) * b⌋₊ ⌊(n : ℝ) ^ (α + ε) * b⌋₊ es ∧ Correct answer A es := ⟨program, program_words⟩

/-- **The first theorem on the word RAM**, without hypotheses. -/
theorem _root_.RangeLIS.Ram.intervalLIS : IntervalLIS := by
  obtain ⟨P, h⟩ := intervalLIS_words
  refine ⟨P, fun a ε hε => ?_⟩
  obtain ⟨C, h⟩ := h a ε hε
  exact ⟨C, fun α n B A policy s a0 a1 hA hn hy ok hs => h α n B A policy s _ a0 a1 hA hn hy ok hs le_rfl⟩

end RangeLIS.Ram.First
