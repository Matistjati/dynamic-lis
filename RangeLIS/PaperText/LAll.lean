import RangeLIS.PaperText.LParts
import RangeLIS.PaperText.FWholeSame

/-!
# `thm:below` for the whole program, from the contracts of its components

`thm_below_all`: for any file `srv`, any leaves `leaf` and any small piece `O` that keep their contracts (`LSpec.lean`), the counted program `textAll srv leaf O` answers right with probability at least `1 - n^(-B)` and has the times of the theorem for every outcome.
The statement is that of `thm_below_program` (`FWhole.lean`), word by word, with `textAll srv leaf O` in place of `textS` and with `St` for what is stored.  `thm_below_lib`: the first instance, with the library's components.
-/

namespace RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf RangeLIS.Steps
open RangeLIS.BelowHalf.Piece (PieceOps pieceOps innerK)
open RangeLIS.BelowHalf.Frame (TermOps leafTerms)
open RangeLIS.BelowHalf.Odds (tapes numBits numBits_le drawS)
open RangeLIS.Headline (prob Stores)
open RangeLIS.PaperText.E (Adversary arr length_arr policy policy_valid toEvent run_eq right_of_exact times_of_below assignTimes lg_le_log error_le prob_up Done)

/-- What `thm:below` says of the program `S K e a c`, for the real number `B`.  `St K e a c w A π t M`: at most `M` words are stored after `t` operations, and at every moment of the next one.  See `thm_below_program` for `Adversary`, `play`, `assignTimes`,
and for the constant `D` of all `O(·)`.

The second probability (all answers right **and** equal to those of `Whole.play`) is **no link between the program and the text**: it follows from the first one, since both give the right answers (`same_answers`), so it holds for every program that is right.
That the program does what the text says is in the lemmas about its parts, and in the definitions: `RouteSim` and `LowSim` (the stored routes and low rectangles are, after every event, those of the procedures of the text), `lem_general_b_text` (`IText.lean`) and `lem_piece_text` (`KText.lean`).
`St` is a parameter: what it says about memory has to be read in its definition, for `textT` in `TextFile.StoresT`. -/
def BelowText (S : ℕ → ℕ → ℕ → ℕ → Service (List Bool)) (St : ℕ → ℕ → ℕ → ℕ → List Bool → List ℤ → Policy → ℕ → ℕ → Prop) (B : ℝ) : Prop :=
    ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊; let bits := numBits a a; let S := S K e a a
      ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
        ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
          let run := fun w t => E.play S adv t (S.start w (arr n A)).val A []
          (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (bits n)) fun w => E.AllRight (run w t)) ∧
          (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - 2 * (n : ℝ) ^ (-B) ≤ prob (tapes (bits n)) fun w => E.AllRight (run w t) ∧
            ((run w t).map Done.ans).reverse = (Whole.play (Whole.textPar n) (chiOf (drawS a a n w).val) A adv t).2.2) ∧
          ∀ w ∈ tapes (bits n), ((S.start w (arr n A)).cost : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧
            ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧ St K e a a w (arr n A) (policy adv) t M) ∧
              (∀ x ∈ run w t, ∀ l r, x.op = .report l r → (x.steps : ℝ) ≤ D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C) ∧
              ∀ t' : ℕ, (((assignTimes (run w t)).take t').sum : ℝ) ≤ t' * (D * (n : ℝ) ^ (4 / 9 : ℝ) * Real.logb 2 n ^ C)

variable {ι γ τ ν : Type}

/-- **`thm:below` for the whole program**, for every file, all leaves and every small piece that keep their contracts. -/
theorem thm_below_all {srv : Index (List Bool) → Service (List Bool)} {St : StoreSpec} {leaf : TermOps} {O : PieceOps ι γ τ ν} (hS : FileGood srv St) (hL : LeafGood leaf) (hO : SmallGood O) (B : ℝ) (hB : 1 ≤ B) :
    BelowText (textAll srv leaf O) (St (epochA leaf O)) B := by
  set a := ⌈B⌉₊
  have Ba : B ≤ a := Nat.le_ceil B
  obtain ⟨K, e, C, p, main⟩ := main_spec srv St leaf O hS hL hO a a
  refine ⟨K, e, p, (C * 3 ^ p + 128 * (2 * a + a + 12) * 9 : ℕ), ?_⟩
  intro a' bits S n hn
  obtain ⟨l1, l2⟩ := lg_le_log hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set lg := Real.logb 2 n
  set D : ℝ := ((C * 3 ^ p + 128 * (2 * a + a + 12) * 9 : ℕ) : ℝ) with hD
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have price : ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) ≤ D * lg ^ p := by
    calc ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) = C * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ p := by push_cast; ring
      _ ≤ C * (3 * lg) ^ p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l1 p) (Nat.cast_nonneg _)
      _ = ((C * 3 ^ p : ℕ) : ℝ) * lg ^ p := by rw [mul_pow]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _)) (by positivity)
  refine ⟨?_, fun A adv valid => ?_⟩
  · calc ((numBits a a n : ℕ) : ℝ) ≤ ((128 * (2 * a + a + 12) * (Nat.log 2 (n + 2) + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.2 (numBits_le a a n)
      _ = 128 * (2 * a + a + 12) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ 128 * (2 * a + a + 12) * (3 * lg) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l1 2) (by positivity)
      _ = ((128 * (2 * a + a + 12) * 9 : ℕ) : ℝ) * lg ^ 2 := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left _ _)) (by positivity)
  · intro run
    obtain ⟨-, m2, m3, -⟩ := main n (arr n A) (by omega) length_arr
    have same : ∀ w t, S.play w (arr n A) (policy adv) t = (run w t).map toEvent := fun w t => run_eq S adv t _ A []
    have right : ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (numBits a a n)) fun w => E.AllRight (run w t) := by
      intro t ht
      have ta : t ≤ n ^ a := by
        have : (t : ℝ) ≤ ((n ^ a : ℕ) : ℝ) := by
          push_cast; rw [← Real.rpow_natCast]; exact ht.trans (Real.rpow_le_rpow_of_exponent_le n1 Ba)
        exact_mod_cast this
      refine le_trans (sub_le_sub_left (error_le hn Ba) 1) ((m3 (policy adv) (policy_valid valid)).trans (prob_up _ fun w ex => ?_))
      have := ex t ta
      unfold Exact at this
      rw [same] at this
      exact right_of_exact S valid t _ A [] this
    refine ⟨right, fun t ht => same_answers hB (by omega) A adv valid t ht _ (right t ht), fun w _ => ⟨?_, fun t => ?_⟩⟩
    · have := (m2 w).1
      calc ((S.start w (arr n A)).cost : ℝ) ≤ ((C * (Nat.log 2 (n + 2) + 1) ^ p * n : ℕ) : ℝ) := Nat.cast_le.2 this
        _ = ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) * n := Nat.cast_mul ..
        _ ≤ D * lg ^ p * n := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)
        _ = _ := by ring
    · obtain ⟨b1, -, b3⟩ := (m2 w).2 (policy adv) (policy_valid valid) t
      have x0 : (0 : ℝ) ≤ (n : ℝ) ^ (4 / 9 : ℝ) := by positivity
      have up : ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) ≤ D * (n : ℝ) ^ (4 / 9 : ℝ) * lg ^ p :=
        (mul_le_mul_of_nonneg_right price x0).trans_eq (by ring)
      rw [same] at b1
      obtain ⟨c1, c2⟩ := times_of_below (mul_nonneg (Nat.cast_nonneg _) x0) b1
      refine ⟨⟨_, ?_, b3⟩, fun x hx l r hl => (c2 x hx l r hl).trans up, fun t' => (c1 t').trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))⟩
      calc ((C * (Nat.log 2 (n + 2) + 1) ^ p * n : ℕ) : ℝ) = ((C * (Nat.log 2 (n + 2) + 1) ^ p : ℕ) : ℝ) * n := Nat.cast_mul ..
        _ ≤ D * lg ^ p * n := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)
        _ = _ := by ring

/-- The first instance: the file, the leaves and the small piece of the library, with the rectangles and the division of the text. -/
theorem thm_below_lib (B : ℝ) (hB : 1 ≤ B) : BelowText (textAll BelowHalf.service leafTerms (pieceOps innerK)) (Stores (epochA leafTerms (pieceOps innerK))) B :=
  thm_below_all libFile libLeaf libSmall B hB

end RangeLIS.PaperText.Below.All
