import RangeLIS.Machine.BelowRoomClaim
import RangeLIS.Machine.BelowPlace

/-!
# The third theorem, assembly 1: what the parts need of the machine follows from `Wide`

`SafeOk` (`BelowRoomClaim.lean`) is asked for settings that are `Wide`, with a number `G` that may be chosen after `K e a c`. The proofs of its parts have hypotheses on the machine. Here each of them is proved from `Wide`,
for `G = 2 * roomG K e a c`:

| Hypothesis | Where it is asked | Theorem |
|---|---|---|
| some number does not fit (`real`) | all parts | `Wide.real`, from `Tight` |
| `BelowSafe.Place σ env` (with `votes`: `2 ^ 60` times the number of random words is at most `Far σ`) | events | `Wide.place` |
| `BelowStart.Place σ env` | building | `Place.start` (`BelowEvent.lean`), from the one above |
| `Ask.Space σ Y V` | queries, maxima | from `BelowSafe.Place`, not here |
| a limit that the program computes is less than `lim`; what can be counted fits | the frame (`BelowTurn.lean`) | `Wide.turn`, `Wide.small`, `Wide.count` |
| an input number is at most `Far σ` | file, start | `Wide.input` |
| `Room σ B A` (`BlocksSafe`), `K9.Room` | pieces | `Place.room`, and the size theorems |

`env` is `parsOf`: the parameters that preprocessing computes, for any random bits. The number of words is `numDraws a c n`, which depends on `a` and `c`: therefore `G` does.

**Size.** `G` contains the number of binary digits of `K` (`digits`), not `K` itself: `G` is a factor of the word size, and the `K` of the counted theorem is huge.

That `Wide` can hold on a machine, for every `G`: `wide_exists` (`BelowRoomTest.lean`). Nothing here is about a state.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1200

namespace RangeLIS.Machine.BelowJoin

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open BelowRoom (Wide)
open BlocksSafe (Far)
open Final (bits)
open PivotAlg (lg)
open Scale (side)
open Odds (numDraws wordBits gridN drawS wordsS)

/-! ### Sizes against `2 ^ bits` -/

theorem two_bits (n B : ℕ) : n + B + 2 ≤ 2 ^ bits n B := Nat.lt_log2_self (n := n + B + 1)

theorem bits_pos (n B : ℕ) : 1 ≤ bits n B := Nat.le_add_left 1 _

/-- `2 ^ k` times a power of `n + B + 2`, against a power of `2 ^ bits`. -/
theorem poly_bits (n B : ℕ) {k i g m : ℕ} (hm : m ≤ 2 ^ k * (n + B + 2) ^ i) (hg : k + i ≤ g) : m ≤ 2 ^ (g * bits n B) := by
  have b := bits_pos n B
  calc m ≤ 2 ^ k * (n + B + 2) ^ i := hm
    _ ≤ 2 ^ (k * bits n B) * (2 ^ bits n B) ^ i := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ b)) (Nat.pow_le_pow_left (two_bits n B) _)
    _ = 2 ^ ((k + i) * bits n B) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hg)

/-- The number of random words. -/
theorem draws_le (a c n B : ℕ) : numDraws a c n ≤ 2 ^ (2 * a + c + 22) * (n + B + 2) ^ 1 := by
  have w : wordBits n ≤ gridN n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have x : 2 * a + c + 12 ≤ 2 ^ (2 * a + c + 12) := (Nat.lt_two_pow_self).le
  have g : gridN n ≤ 2 ^ 6 * (n + B + 2) := by unfold gridN; omega
  calc numDraws a c n ≤ 2 ^ 3 * (2 ^ (2 * a + c + 12) * (2 ^ 6 * (n + B + 2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul x (w.trans g))
    _ = 2 ^ (2 * a + c + 21) * (n + B + 2) := by rw [show 2 * a + c + 21 = 3 + (2 * a + c + 12) + 6 by ring]; ring
    _ ≤ _ := by rw [pow_one]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem words_length (b : ℕ) : ∀ (d : ℕ) (l : List Bool), (wordsS b d l).val.length = d
  | 0, _ => by simp only [wordsS, Steps.val_bind, Steps.val_pure, List.length_nil]
  | d + 1, l => by simp only [wordsS, Steps.val_bind, Steps.val_pure, List.length_cons, words_length b d]

theorem draw_length (a c n : ℕ) (ω : List Bool) : (drawS a c n ω).val.length = numDraws a c n := by rw [Odds.drawS_val, words_length]

/-- The number of binary digits of `K` (and 1 for `K = 0`). -/
def digits (K : ℕ) : ℕ := Nat.log 2 K + 1

theorem lt_digits (K : ℕ) : K < 2 ^ digits K := Nat.lt_pow_succ_log_self (by norm_num) K

/-- What the program multiplies `n` with: `K lg(n) ^ e`. -/
theorem log_le (K e n B : ℕ) : K * lg n ^ e * n ≤ 2 ^ digits K * (n + B + 2) ^ (e + 1) := by
  have l : lg n ≤ n + B + 2 := by
    have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
    unfold lg; omega
  calc K * lg n ^ e * n ≤ 2 ^ digits K * (n + B + 2) ^ e * (n + B + 2) := Nat.mul_le_mul (Nat.mul_le_mul (lt_digits K).le (Nat.pow_le_pow_left l _)) (by omega)
    _ = _ := by ring

/-! ### The number `G` -/

/-- Half of `G`: enough for all parts. It is logarithmic in `K`. -/
def roomG (K e a c : ℕ) : ℕ := 2000 + digits K + e + 2 * a + c

variable {σ : Setting} {K e a c n B : ℕ}

section
variable (w : Wide σ K e a c (2 * roomG K e a c) n B)
include w

/-- **Some number does not fit.** -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.real : ∃ y, σ.fits y = false := by
  refine ⟨(2 ^ (σ.L - 1) + 1 : ℕ), ?_⟩
  by_contra h
  have := w.tight.fits ((2 ^ (σ.L - 1) + 1 : ℕ) : ℤ) (by simpa using h)
  rw [Int.natAbs_natCast] at this
  omega

/-- **A number that is polynomial in `n + B` is at most `Far σ`.** -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.far {k i m : ℕ} (hm : m ≤ 2 ^ k * (n + B + 2) ^ i) (hg : k + i ≤ roomG K e a c) : (m : ℤ) ≤ Far σ := by
  have h := poly_bits n B hm hg
  have p : 2 ^ (2 * roomG K e a c * bits n B) ≤ 2 ^ (σ.L - 1) := w.big.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans w.slow.lim)
  have q := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 p
  rw [Nat.mul_assoc] at q
  have : m ≤ 2 ^ (σ.L / 2) := h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold Far
  exact_mod_cast this

/-- **A limit that is polynomial can be counted.** -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.count {k i m : ℕ} (hm : m ≤ 2 ^ k * (n + B + 2) ^ i) (hg : k + i ≤ roomG K e a c) : m + 1 ≤ σ.lim := by
  have h := poly_bits n B hm hg
  have b := bits_pos n B
  refine le_trans (Nat.succ_le_of_lt (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_))) w.big
  exact Nat.mul_lt_mul_of_pos_right (by unfold roomG; omega) b

/-- Input numbers. -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.input {z : ℤ} (hz : |z| ≤ 2 ^ 10 * ((n : ℤ) + B + 2)) : |z| ≤ Far σ := by
  have := w.far (m := 2 ^ 10 * (n + B + 2)) (k := 10) (i := 1) (by rw [pow_one]) (by unfold roomG; omega)
  push_cast at this
  exact hz.trans this

/-- **The limits of the frame**: `2 ^ 10 K lg(n) ^ e n` is more than the credit, a phase and a query together. -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.limits : 2 ^ 10 * (K * lg n ^ e * n) + 1 ≤ σ.lim ∧ ((2 ^ 10 * (K * lg n ^ e * n) : ℕ) : ℤ) ≤ Far σ := by
  have h : 2 ^ 10 * (K * lg n ^ e * n) ≤ 2 ^ (10 + digits K) * (n + B + 2) ^ (e + 1) := by
    rw [pow_add, Nat.mul_assoc (2 ^ 10) (2 ^ digits K)]
    exact Nat.mul_le_mul_left _ (log_le K e n B)
  exact ⟨w.count h (by unfold roomG; omega), w.far h (by unfold roomG; omega)⟩

/-- What can be counted fits. -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.small (m : ℕ) (hm : m ≤ σ.lim) : σ.fits m = true :=
  σ.small _ (by rw [Int.natAbs_natCast]; exact hm.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans w.slow.lim))

/-- **What the frame asks** (`BelowTurn.loop_safe`): the credit of an epoch, a phase, the clock and the points of a phase together. -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.turn (hn : 1 ≤ n) {X : ℕ} {ws : List ℕ} : (Env.std n (side n) X ws).E * cap K e n + cap K e n + (Env.std n (side n) X ws).E + 60 * n + 60 ≤ σ.lim := by
  obtain ⟨p, q, -⟩ := limits_size K e hn
  have e5 := p 5 (by norm_num)
  have one : 1 ≤ side n ^ 5 := Nat.one_le_pow _ _ (by have := Scale.two_le_side n; omega)
  change side n ^ 5 * cap K e n ≤ 2 ^ 9 * (K * lg n ^ e * n) at q
  change side n ^ 5 ≤ 2 ^ 9 * n at e5
  have u : cap K e n ≤ side n ^ 5 * cap K e n := Nat.le_mul_of_pos_left _ one
  change side n ^ 5 * cap K e n + cap K e n + side n ^ 5 + 60 * n + 60 ≤ σ.lim
  have l := log_le K e n B
  have x : n + B + 2 ≤ (n + B + 2) ^ (e + 1) := Nat.le_self_pow (by omega) _
  have k1 : (n + B + 2) ^ (e + 1) ≤ 2 ^ digits K * (n + B + 2) ^ (e + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have h : 2 ^ 11 * (2 ^ digits K * (n + B + 2) ^ (e + 1)) ≤ 2 ^ (11 + digits K) * (n + B + 2) ^ (e + 1) := le_of_eq (by rw [pow_add]; ring)
  have := w.count h (by unfold roomG; omega)
  omega

/-- `2 ^ 60` times the number of random words. -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.votes (ω : List Bool) : 2 ^ 60 * ((drawS a c n ω).val.length : ℤ) ≤ Far σ := by
  have h : 2 ^ 60 * numDraws a c n ≤ 2 ^ (2 * a + c + 82) * (n + B + 2) ^ 1 := by
    rw [show 2 * a + c + 82 = 60 + (2 * a + c + 22) by ring, pow_add (2 : ℕ) 60, Nat.mul_assoc (2 ^ 60)]
    exact Nat.mul_le_mul_left _ (draws_le a c n B)
  have := w.far h (by unfold roomG; omega)
  rw [draw_length]
  exact_mod_cast this

/-- **The place of all epochs of a run**: for any random bits, and an array of `X / 2` cells. -/
theorem _root_.RangeLIS.Machine.BelowRoom.Wide.place (hn : 1 ≤ n) (ω : List Bool) {X : ℕ} (hX : X ≤ 24 * n) : BelowSafe.Place σ (Env.std n (side n) X (drawS a c n ω).val) where
  pos := hn
  std := ⟨X, _, rfl, hX, words_size a c n ω⟩
  real := w.real
  votes := w.votes ω
  far := by
    have h : 2 ^ 1000 * (n + 2) ^ 60 ≤ 2 ^ 1000 * (n + B + 2) ^ 60 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have := w.far h (by unfold roomG; omega)
    exact_mod_cast this

end

end RangeLIS.Machine.BelowJoin
