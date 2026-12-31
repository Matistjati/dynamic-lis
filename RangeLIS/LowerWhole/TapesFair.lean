module

public import RangeLIS.LowerWhole.TapesBits
public import RangeLIS.LowerWhole.TapesAverage
public import RangeLIS.LowerWhole.MasksRun

/-!
# Changing the coordinates of the uniform seed

The bijections in `TapesBits` preserve each event's probability and every worst-case
time bound. The number of bit positions is polynomial even when the structure
can run forever on some infinite tapes. The whole tape need never be generated up front.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

def Poly (f : ℕ → ℕ) := ∃ K e : ℕ, ∀ n : ℕ, 1 ≤ n → f n ≤ K * n ^ e

namespace Draw

/-- For larger dimensions the two logarithms together are bounded by a geometric
sequence. The finitely many remaining cases are computed below. -/
theorem rank_envelope : ∀ k : ℕ, 3 ≤ k → (4 * k + 10) * (k + 2) ≤ 15 * 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | k + 4, _ => by
    have := rank_envelope (k + 3) (by omega)
    rw [show k + 4 = k + 3 + 1 by omega, pow_succ]
    nlinarith

theorem rank_size (n : ℕ) (hn : 1 ≤ n) : (masks n).size ≤ 540 * n ^ 2 := by
  let k := Nat.log 2 n
  have ht : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hl : copiesHalf n * Masks.bits n ≤ 540 * n := by
    by_cases h : k < 3
    · have h₈ : n < 8 := ht.trans_le (Nat.pow_le_pow_right (by decide) h)
      have small : ∀ i : Fin 8, 1 ≤ i.val →
          copiesHalf i.val * Masks.bits i.val ≤ 540 * i.val := by decide
      exact small ⟨n, h₈⟩ hn
    have hb : 48 * n ^ 4 < 2 ^ (4 * k + 10) := by
      calc
        _ < 64 * (2 ^ (k + 1)) ^ 4 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le _))
        _ = _ := by
          rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul, ← pow_add,
            show 6 + (k + 1) * 4 = 4 * k + 10 by omega]
    have he := Nat.log_lt_of_lt_pow (by positivity) hb
    have hh := (rank_envelope k (by omega)).trans
      (Nat.mul_le_mul_left 15 (Nat.pow_log_le_self 2 (by omega : n ≠ 0)))
    change 36 * (Nat.log 2 (48 * n ^ 4) + 1) * (k + 2) ≤ 540 * n
    have := Nat.mul_le_mul_right (k + 2)
      (show Nat.log 2 (48 * n ^ 4) + 1 ≤ 4 * k + 10 from he)
    linarith
  change copiesHalf n * (n * Masks.bits n) ≤ _
  rw [Nat.mul_comm n, ← Nat.mul_assoc, sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right n hl

theorem rank_charge : RankCharge := by
  intro n kb tiles hn hk
  apply (rank_size n hn).trans
  apply Nat.mul_le_mul_left
  rw [sq]
  exact le_trans (by omega : n * n ≤ n * n + tiles + 1) (Nat.le_mul_of_pos_left _ hk)

end Draw

namespace Poly

variable {f g : ℕ → ℕ}

theorem const (a : ℕ) : Poly (fun _ => a) := ⟨a, 0, by simp⟩

theorem dimension : Poly (fun n => n) := ⟨1, 1, by simp⟩

theorem mono (hf : Poly f) (h : ∀ n, 1 ≤ n → g n ≤ f n) : Poly g := by
  obtain ⟨k, d, he⟩ := hf
  exact ⟨k, d, fun n hn => (h _ hn).trans (he _ hn)⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨k, d, he⟩ := hf
  obtain ⟨l, e, ht⟩ := hg
  refine ⟨k + l, max d e, fun n hn => (Nat.add_le_add (he n hn) (ht n hn)).trans ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨k, d, he⟩ := hf
  obtain ⟨l, e, ht⟩ := hg
  refine ⟨k * l, d + e, fun n hn => (Nat.mul_le_mul (he n hn) (ht n hn)).trans ?_⟩
  rw [pow_add, mul_mul_mul_comm]

theorem pow (hf : Poly f) (d : ℕ) : Poly (fun n => f n ^ d) := by
  obtain ⟨k, e, h⟩ := hf
  refine ⟨k ^ d, e * d, fun n hn => (Nat.pow_le_pow_left (h n hn) d).trans ?_⟩
  rw [mul_pow, pow_mul]

theorem log (hf : Poly f) : Poly (fun n => Nat.log 2 (f n)) :=
  hf.mono fun _ _ => Nat.log_le_self _ _

theorem half : Poly copiesHalf :=
  (const 36).mul ((((const 48).mul (dimension.pow 4)).log).add (const 1))

theorem masks : Poly (fun n => (Draw.masks n).size) := ⟨540, 2, Draw.rank_size⟩

theorem voters (W d : ℕ) (hf : Poly f) (hg : Poly g) :
    Poly (fun n => (Draw.voters (f n) W d (g n)).size) := by
  have ht : Poly (fun n => fuel W d (g n)) :=
    ((const 24).mul ((const W).mul ((hg.add (const 1)).pow d))).add (const 1)
  exact ((const 2).mul hf).mul (ht.add (ht.add ht))

theorem tile {x y H : ℕ} (ht : TileExps x y H) :
    Poly (fun n => (sizes x y H n).c) ∧ Poly (fun n => (sizes x y H n).b) := by
  refine ⟨dimension.mono fun _ hn => (Voting.sizes_ok ht hn).2.2, dimension.mono ?_⟩
  intro n hn
  exact (Nat.le_mul_of_pos_left _ (sizes x y H n).hc).trans (Voting.sizes_ok ht hn).2.1

theorem horizon {x y H : ℕ} (ht : TileExps x y H) :
    Poly (fun n => horizonW parProg (sizes x y H n) n) ∧
    Poly (fun n => horizonW lenProg (sizes x y H n) n) ∧
    Poly (fun n => horizonW thresholdProg (sizes x y H n) n) := by
  obtain ⟨hc, hb⟩ := tile ht
  have s (k : ℕ) := ((const k).mul (hc.pow 3)).mul hb
  have t (k : ℕ) := ((const k).mul hc).mul hb
  have u := hc.mul (hb.add (hc.mul hc))
  exact ⟨(s 2200).add (dimension.mul ((t 332).add u)),
    (s 2200).add (dimension.mul ((t 332).add hc)),
    (s 5000).add (dimension.mul ((t 2000).add u))⟩

end Poly

/-- Bijection of seed spaces suffices for both uniform probability and worst-case cost. -/
theorem fair_of_poly {A : ROMvAlg} (s : ∀ n, Draw (A.Seed n)) (hp : Poly (fun n => (s n).size)) :
    FairSeed A s := by
  refine ⟨?_, ?_, hp⟩
  · have eq : ROMvCorrect A = ROMvCorrect (fair A s) := by
      unfold ROMvCorrect
      apply propext
      simp only [fair, prob_equiv (s _).use]
      rfl
    exact (iff_of_eq eq).symm
  · intro ε
    constructor
    · rintro ⟨k, h⟩
      refine ⟨k, fun n M vs w hn hv => ?_⟩
      obtain ⟨v, rfl⟩ := (s n).use.surjective w
      exact h n M vs v hn hv
    · rintro ⟨k, h⟩
      exact ⟨k, fun n M vs v hn hv => h n M vs ((s n).use v) hn hv⟩

namespace Draw

variable (kb : ℕ) {x y H : ℕ} (ht : TileExps x y H) (D : Machine) (W d p : ℕ) (q c a : ℚ)

include ht

theorem auto_fair :
    FairSeed _ (auto kb x y H D W d p q c a) :=
  fair_of_poly _ (Poly.voters _ _ Poly.half ((Poly.horizon ht).1.add (Poly.const 1)))

theorem paid_fair (b : ℚ) :
    FairSeed _ (paid kb x y H D W d p q c a b) :=
  fair_of_poly _ (Poly.masks.add (Poly.voters _ _ ((Poly.const 3).mul Poly.half)
    (Poly.horizon ht).2.1))

theorem fixed_fair :
    FairSeed _ (fixed kb x y H D W d p q c a) :=
  fair_of_poly _ (Poly.voters _ _ Poly.half ((Poly.horizon ht).2.2.add (Poly.const 1)))

end Draw

end Tapes
end RangeLIS.Lower.Whole
