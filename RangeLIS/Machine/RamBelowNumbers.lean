import RangeLIS.Machine.RamMainBelow
import RangeLIS.Machine.BelowJoin

/-!
# The third theorem on the word RAM, with numbers

`Ram.BelowHalfLIS` says that for each `a`, `c` there are a word size `W · bits`, a constant `C` and an exponent `k`. Here they are numbers (`Third.numbers`), without hypotheses:

* words of `W · bits` bits, for **every** `W ≥ 12200 + 32 (a + c)`;
* `k = 214`, for all `a`, `c`;
* `C = 2 ^ (4112 + 5 (a + c)) · W`.

Where the numbers come from (`W`: the largest of these, they are not added):

| What needs it | How much |
|---|---|
| the numbers that the program makes fit, with their bounds in `BelowJoin.lean` (`roomG`; its summand 2000 is larger than needed) | about 12100 |
| all addresses are words (`cells_fit`) | about 8700 |
| the counted memory can be counted | about 8500 |
| the certificates have room (`topQ`) | about 6500 |

The largest part of `C` is the constant of the counted theorem, with `2 ^ 213` at most `2 ^ 4011` for `a = c = 0` (`BelowConst.lean`); the machine adds about 100 to the exponent.

For `B = n` and `a = c = 0` the bound `n ^ (4 / 9) · C · bits ^ k` is below `n` from about `n = 2 ^ 12677` on (computed outside Lean).

What it does NOT say: that so large numbers are needed. Nobody has tried to make them small.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Third

open RangeLIS.Final (Tree)
open RangeLIS.Machine.BelowRoom (below_words_at HeapClaim initV progV tree_of topQ topQ_le wordK wordK_pos wordK_le init_pairs prog_pairs init_fits prog_fits)
open RangeLIS.Machine.BelowConst (limK limK_le countC countC_le countC_pos counted)
open RangeLIS.Machine.BelowJoin (roomG digits safe_ok)

/-! ### Logarithms -/

theorem s_le (a c : ℕ) : 2 * a + c + 12 ≤ 2 ^ (4 + (a + c)) := by
  have h : ∀ x : ℕ, 12 + 2 * x ≤ 2 ^ 4 * 2 ^ x := fun x => by
    induction x with
    | zero => norm_num
    | succ x ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := x); omega
  rw [pow_add]
  exact le_trans (by omega) (h (a + c))

theorem pow_four (a c n : ℕ) : 2 ^ n * (2 * a + c + 12) ^ 4 ≤ 2 ^ (n + 16 + 4 * (a + c)) := by
  calc _ ≤ 2 ^ n * (2 ^ (4 + (a + c))) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (s_le a c) _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

theorem log_le {x n : ℕ} (h : x ≤ 2 ^ n) : Nat.log 2 x ≤ n := (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) n)

theorem limK_pow (a c : ℕ) : limK a c ≤ 2 ^ (815 + 4 * (a + c)) := (limK_le a c).trans (pow_four a c 799)
theorem const_pow (a c : ℕ) : countC a c * 2 ^ 213 ≤ 2 ^ (4011 + 4 * (a + c)) := (countC_le a c).trans (pow_four a c 3995)

/-- Something small beside a power of two. -/
theorem small_pow {x z n : ℕ} (hz : z ≤ 2 ^ 29) (hn : 30 ≤ n) (hx : x ≤ n) : z + x ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 30 + m ≤ 30 * 2 ^ m := by have := Nat.lt_two_pow_self (n := m); omega
  have h2 : 2 ^ 29 * 1 ≤ 2 ^ 29 * 2 ^ m := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  rw [pow_add]
  omega

/-! ### The heap machine -/

/-- **The third theorem on the machine with pairs, with numbers**, for the two programs with their names. -/
theorem heap_numbers_at (a c : ℕ) {I P : Tree} (hI : I.val = initV (limK a c) 211 a c) (hP : P.val = progV (limK a c) 211 a c) :
    ∃ K, 1 ≤ K ∧ K ≤ 2 ^ (4070 + 5 * (a + c)) ∧ ∀ W ≥ 12200 + 32 * (a + c), HeapClaim a c I P W (K * W) 214 := by
  have hK := limK_pow a c
  have hC := const_pow a c
  have pos : 1 ≤ countC a c * 2 ^ 213 := Nat.mul_pos (countC_pos a c) (Nat.two_pow_pos _)
  have g0 : 10 ^ 8 + (211 + (a + c)) ≤ 2 ^ (815 + 4 * (a + c)) := small_pow (by norm_num) (by omega) (by omega)
  refine ⟨wordK I P (64 * (2 * a + c + 12) + 7) (countC a c * 2 ^ 213), wordK_pos _ _ _ _, ?_, fun W hW => ?_⟩
  · refine (wordK_le hI hP (Nat.le_add_left _ _) pos).trans ?_
    calc _ ≤ 2 ^ 55 * (2 ^ (4 + (a + c)) * 2 ^ (4011 + 4 * (a + c))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (s_le a c) hC)
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  · have g1 : digits (limK a c) ≤ 816 + 4 * (a + c) := by have := log_le hK; unfold digits; omega
    have g2 : 2 * (2 * roomG (limK a c) 211 a c) ≤ W := by unfold roomG; omega
    have g3 : 2 * (Nat.log 2 (countC a c * 2 ^ 213) + 213 + 15) ≤ W := by have := log_le hC; omega
    have g4 : 8 * (Nat.log 2 (topQ (limK a c) 211 a c + 1) + 1) ≤ W := by
      have h1 := topQ_le (limK a c) 211 a c
      have h2 : 4 * 10 ^ 8 + (212 + (a + c)) ≤ 2 ^ (815 + 4 * (a + c)) := small_pow (by norm_num) (by omega) (by omega)
      have h3 : topQ (limK a c) 211 a c + 1 ≤ 2 ^ (816 + 4 * (a + c)) := by
        rw [show 816 + 4 * (a + c) = (815 + 4 * (a + c)) + 1 by ring, pow_succ]
        generalize 2 ^ (815 + 4 * (a + c)) = m at *
        clear hC pos
        omega
      have := log_le h3
      omega
    have g5 : ∀ L ≥ W, 2 ^ (815 + 4 * (a + c)) < 2 ^ L := fun L hL => Nat.pow_lt_pow_right (by norm_num) (by omega)
    generalize 2 ^ (815 + 4 * (a + c)) = m at *
    clear hC pos
    exact below_words_at (counted a c) (safe_ok _ _ _ _) hI hP rfl (by omega) g2 g3 g4 fun L hL =>
      ⟨init_fits hI (by omega) hK (by omega) (by omega) (by omega) (g5 L hL), prog_fits hP (by omega) hK (by omega) (by omega) (by omega) (g5 L hL)⟩

theorem heap_numbers (a c : ℕ) : ∃ (I P : Tree) (K : ℕ), I.pairs ≤ 10 ^ 9 ∧ P.pairs ≤ 10 ^ 9 ∧ 1 ≤ K ∧ K ≤ 2 ^ (4070 + 5 * (a + c)) ∧ ∀ W ≥ 12200 + 32 * (a + c), HeapClaim a c I P W (K * W) 214 := by
  obtain ⟨I, hI⟩ := tree_of (initV (limK a c) 211 a c)
  obtain ⟨P, hP⟩ := tree_of (progV (limK a c) 211 a c)
  obtain ⟨K, h⟩ := heap_numbers_at a c hI hP
  exact ⟨I, P, K, init_pairs hI, prog_pairs hP, h⟩

/-! ### The RAM -/

/-- The constant of the simulation, for a program of at most `2 · 10 ^ 9` pairs. -/
theorem ram_big {D K W s m : ℕ} (hD : D ≤ 2 ^ 40) (hK : K ≤ 2 ^ m) (hs : 512 * s + 2 ≤ 2 ^ m) (W1 : 1 ≤ W) : D * (512 * s + 2 * (K * W) + 2) ≤ 2 ^ (m + 42) * W := by
  have h1 : 2 ^ m ≤ 2 ^ m * W := Nat.le_mul_of_pos_right _ W1
  have h2 : K * W ≤ 2 ^ m * W := Nat.mul_le_mul_right _ hK
  calc D * (512 * s + 2 * (K * W) + 2) ≤ 2 ^ 40 * (4 * (2 ^ m * W)) := by
        refine Nat.mul_le_mul hD ?_
        generalize 2 ^ m * W = y at *
        generalize K * W = z at *
        clear hK
        omega
    _ = _ := by rw [pow_add]; ring

/-- `of_heap` with numbers: `m` bounds the logarithm of the constant of the machine with pairs. -/
theorem of_heap_numbers {a c K m k W₀ : ℕ} {I P : Tree} (b1 : I.pairs ≤ 10 ^ 9) (b2 : P.pairs ≤ 10 ^ 9) (K1 : 1 ≤ K) (hK : K ≤ 2 ^ m) (hs : 512 * (2 * a + c + 12) + 2 ≤ 2 ^ m) (hk : 2 ≤ k) (hW : 2 * (m + 42 + k + 2) + 8 ≤ W₀)
    (h : ∀ W ≥ W₀, HeapClaim a c I P W (K * W) k) : ∃ Q : Program, ∀ W ≥ W₀, Claim a c Q W (2 ^ (m + 42) * W) k := by
  obtain ⟨Q, D, bD, ram⟩ := of_heap I P
  refine ⟨Q, fun W hW' => ?_⟩
  have W1 : 1 ≤ W := by omega
  have g := ram (K := 2 ^ (m + 42)) (h W hW') (by omega) (Nat.mul_pos K1 W1) (ram_big (bD.trans (by omega)) hK hs W1) (by rw [Nat.log_pow (by norm_num), max_eq_left hk]; omega)
  rwa [max_eq_left hk] at g

theorem room_small (a c : ℕ) : 512 * (2 * a + c + 12) + 2 ≤ 2 ^ (4070 + 5 * (a + c)) := by
  have e := s_le a c
  have l : 2 ^ 10 * 2 ^ (4 + (a + c)) ≤ 2 ^ (4070 + 5 * (a + c)) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine le_trans ?_ l
  generalize 2 ^ (4 + (a + c)) = y at *
  clear l
  omega

/-- **The third theorem on the RAM, with numbers**: for each `a`, `c` one program, for every `W` from `12200 + 32 (a + c)` on. `Claim` is the body of `Ram.BelowHalfLIS`, word for word. -/
theorem numbers (a c : ℕ) : ∃ P : Program, ∀ W ≥ 12200 + 32 * (a + c), Claim a c P W (2 ^ (4112 + 5 * (a + c)) * W) 214 := by
  obtain ⟨I, P, K, b1, b2, K1, hK, h⟩ := heap_numbers a c
  have hs := room_small a c
  obtain ⟨m, hm⟩ : ∃ m, m = 4070 + 5 * (a + c) := ⟨_, rfl⟩
  rw [← hm] at hK hs
  rw [show 4112 + 5 * (a + c) = m + 42 by omega]
  have hW : 2 * (m + 42 + 214 + 2) + 8 ≤ 12200 + 32 * (a + c) := by clear hK hs h b1 b2 K1; omega
  exact of_heap_numbers b1 b2 K1 hK hs (by norm_num) hW h

/-- One word size and one constant for each `a`, `c`. -/
theorem numbers_one (a c : ℕ) : ∃ P : Program, Claim a c P (12200 + 32 * (a + c)) (2 ^ (4112 + 5 * (a + c)) * (12200 + 32 * (a + c))) 214 := (numbers a c).imp fun _ h => h _ le_rfl

/-- It is `Ram.BelowHalfLIS`, with its numbers. -/
theorem of_numbers : BelowHalfLIS := fun a c => let ⟨P, h⟩ := numbers_one a c; ⟨P, _, _, _, h⟩

end RangeLIS.Ram.Third
