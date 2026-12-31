module

public import RangeLIS.BelowHalf.SizeMain
public import RangeLIS.BelowHalf.SizeWordsTerm

/-!
# The size of the numbers in `rangeLisS`, in one statement

**`stored_small`**: for every array of `n ≥ 1` values, every tape, every policy and every number of operations, all numbers in the state of the service are between `-2 ^ 64 (n + 2) ^ 5` and
`2 ^ 64 (n + 2) ^ 5`; the limits for a phase and for a query, and the credit, are at most `2 ^ 9 K (lg n) ^ e n`; and the array of the values is the present array.

**What "all numbers in the state" means is the definition `Words.state`** (`SizeWords.lean`): it goes through all types by the patterns of their constructors. The insides of the short and leg
indices of `CubeBlock` are in it (`Words.index`), new ones and changed ones. Without a condition are the values of the array, which are only compared and copied, Boolean values, and the kind of a term.
Not in the statement: numbers that exist only during an operation, and the lengths of lists and arrays.

A number that is at most `2 ^ 64 (n + 2) ^ 5` has at most `5 log₂ (n + 2) + 66` bits, sign included.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS Gap
open scoped Scale
open PivotAlg (lg)
open Odds (gridN)
open Scale (side)
open Words (Big Room)

/-- `2 ^ 64 (n + 2) ^ 5` is large enough for all clauses. -/
theorem room {n Y : ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) {ws : List ℕ} (hw : ∀ w ∈ ws, w < 128 * (n + 2)) : Room (Env.std n (side n) Y ws) (2 ^ 64 * ((n : ℤ) + 2) ^ 5) := by
  have deep := inside_bounds hn hY ws
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := bounds hn hY ws
  have par := (limits_size 1 0 hn).1
  have e : side n ^ 5 ≤ 2 ^ 9 * n := par 5 (by norm_num)
  have t : side n ^ 4 ≤ 2 ^ 9 * n := par 4 (by norm_num)
  have big : 2 ^ 12 * ((n : ℤ) + 2) ≤ 2 ^ 64 * ((n : ℤ) + 2) ^ 5 := by
    have h : (1 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := one_le_pow₀ (by omega)
    have : ((n : ℤ) + 2) * 1 ≤ ((n : ℤ) + 2) * ((n : ℤ) + 2) ^ 4 := mul_le_mul_of_nonneg_left h (by omega)
    have e : ((n : ℤ) + 2) * ((n : ℤ) + 2) ^ 4 = ((n : ℤ) + 2) ^ 5 := by ring
    omega
  generalize (2 : ℤ) ^ 64 * ((n : ℤ) + 2) ^ 5 = Λ at *
  refine ⟨⟨b12, by push_cast at b15 ⊢; exact b15, b8, ⟨by change (256 : ℤ) ≤ Λ; omega, ?_⟩, deep.1⟩, ?_, fun w h => ?_, ?_, ?_, ⟨?_, b13⟩, deep.2, ?_, ?_, b11⟩
  · change ((side n ^ 5 : ℕ) : ℤ) ≤ Λ; omega
  · change ((Route.four (side n) : ℕ) : ℤ) ≤ Λ; rw [Route.four_eq]; omega
  · have := hw w h; omega
  · change (Y : ℤ) ≤ Λ; omega
  · change ((side n ^ 4 : ℕ) : ℤ) ≤ Λ; omega
  · change 2 * (leafH n : ℤ) + 4 ≤ Λ; unfold leafH; push_cast; omega
  · change ((Y + 2 * n + side n ^ 4 : ℕ) : ℤ) ≤ Λ; omega
  · change (256 : ℤ) ≤ Λ; omega

theorem lay_of {n : ℕ} {B : ℤ} (h : (n : ℤ) ≤ B) : ∀ t : Gap.Lay, LayIn n t → Words.lay B t
  | .leaf _ _, ⟨a, b⟩ => ⟨by omega, fun x hx => by have := b x hx; rw [abs_le]; omega⟩
  | .node _ l r, ⟨a, b, c⟩ => ⟨by omega, lay_of h l b, lay_of h r c⟩

/-- **All numbers that `rangeLisS` stores are small**, on every tape, against every policy, after any number `s` of operations. -/
theorem stored_small (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let n := A.length
    let S := rangeLisS K e a c
    let r := S.reach π s (S.start bits A).val []
    Words.state (2 ^ 64 * ((n : ℤ) + 2) ^ 5) (2 ^ 9 * (K * lg n ^ e * n)) r.1 ∧ r.1.1.keys = (arrayRun A r.2).toArray := by
  intro n S r
  obtain ⟨F, G⟩ := sizes K e a c A hA bits hπ s
  change FileSize n (arrayRun A r.2) r.1.1 at F
  have own : (buildS A).val.own.size ≤ 12 * n := by
    have := (buildS_spec A).1.length_slots
    have : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
    have := slotN_le' (show 1 ≤ A.length from hA); omega
  have R := room (ws := (Odds.drawS a c n bits).val) hA (show 2 * (buildS A).val.own.size ≤ 24 * n by omega) (words_size a c n bits)
  obtain ⟨p1, p2, -⟩ := limits_size K e (n := n) hA
  have E1 : 1 ≤ side n ^ 5 := Nat.one_le_pow _ _ (by have := Scale.two_le_side n; omega)
  generalize (2 : ℤ) ^ 64 * ((n : ℤ) + 2) ^ 5 = B at R ⊢
  generalize 2 ^ 9 * (K * lg n ^ e * n) = C at p2 ⊢
  have hU : cap K e n ≤ C := (Nat.le_mul_of_pos_left _ E1).trans p2
  have X12 : (12 * n : ℤ) ≤ B := by
    have := R.leaf.1; change 2 * (leafH n : ℤ) + 4 ≤ B at this; unfold leafH at this; push_cast at this; omega
  have side' : ∀ j ≤ 9, ((side n ^ j : ℕ) : ℤ) ≤ B := fun j hj => by
    have h : ((side n ^ j : ℕ) : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast p1 j hj
    have := R.leaf.1; change 2 * (leafH n : ℤ) + 4 ≤ B at this; unfold leafH at this; push_cast at this; exact h.trans (by omega)
  obtain ⟨T, M, L⟩ := G
  obtain ⟨t1, t2, t3, t4⟩ := F.params
  have g1 : (r.1.1.gap.n : ℤ) ≤ B := by omega
  have g2 : (r.1.1.gap.s : ℤ) ≤ B := by omega
  have g3 : (r.1.1.gap.H : ℤ) ≤ B := by omega
  have g4 : (r.1.1.gap.w : ℤ) ≤ B := by omega
  refine ⟨⟨⟨g1, g2, g3, g4, lay_of (by omega) _ F.tree, fun p hp => ?_⟩, ?_⟩, F.keys⟩
  · obtain ⟨i, h⟩ := Words.getD_of hp
    have := F.own i p h; omega
  · have cr := T.credit_le
    have ag := T.age
    refine ⟨?_, by rw [T.U_eq]; exact hU, by rw [T.Q_eq]; exact hU, fun p hp => ?_, ?_, cr.trans p2, fun x hx => Words.epoch_of R ag.le (L x hx)⟩
    · rw [T.env_eq]
      exact ⟨by change (n : ℤ) ≤ B; omega, by simpa using side' 1 (by norm_num), R.X, R.ws, R.bins, side' 6 (by norm_num), by have := side' 8 (by norm_num); rw [show side n ^ 8 = (side n ^ 4) ^ 2 by ring] at this; exact this,
        side' 5 (by norm_num)⟩
    · have m : some p ∈ r.1.1.slots := by rw [← M]; simpa using hp
      obtain ⟨i, h⟩ := Words.getD_of (a := r.1.1.own) (by simpa [File.slots] using m)
      have := F.own i p h; omega
    · have := side' 5 (by norm_num); change r.1.2.age < side n ^ 5 at ag
      exact (show (r.1.2.age : ℤ) ≤ B by omega)

end RangeLIS.BelowHalf.Frame
