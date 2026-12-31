module

public import RangeLIS.BelowHalf.FrameSpace

/-!
# The size of the numbers in the frame: parameters, limits, credit, age, random words

For **every** structure `O` for epochs, every tape and every sequence of phases, however long.

* So the credit cannot grow with the number of operations: it expires with the epoch. `meter_size`: also the number of steps that `meterS` counts, and the limits that are handed
  to it, are at most `E U`.
* **`limits_size`**, `words_size`: the parameters and limits are at most `2 ^ 9 K (lg n) ^ e n` or powers of `R` up to `N ≤ 2 ^ 9 n`; a random word is below `128 (n + 2)`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open PivotAlg (lg)
open Scale (side)
open Guard (meterS stopS)

variable (O : EpochOps)

/-- What stays true. -/
structure Tame (env : Env) (U Q : ℕ) (F : Frame O.State) : Prop where
  env_eq : F.env = env
  U_eq : F.U = U
  Q_eq : F.Q = Q
  age : F.age < env.E
  credit : F.credit ≤ F.age * U

variable {O} {env : Env} {U Q : ℕ} {F : Frame O.State}

theorem Tame.push (h : Tame O env U Q F) (z : Phase) : Tame O env U Q (pushF O F z).val := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e0 : 0 < env.E := by omega
  cases hl : F.live with
  | none => simp only [pushF, hl, val_bind, val_pure, Frame.off]; exact ⟨h1, h2, h3, e0, Nat.zero_le _⟩
  | some x =>
    simp only [pushF, hl, val_bind]
    cases (meterS (F.credit + F.U) (O.push F.env x z.head z.fill)).val with
    | none => simp only [val_pure, Frame.off]; exact ⟨h1, h2, h3, e0, Nat.zero_le _⟩
    | some r =>
      obtain ⟨y, v⟩ := r
      by_cases h : F.age + 1 < F.env.E
      · simp only [h, if_true, val_pure]
        exact ⟨h1, h2, h3, h1 ▸ h, by dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega⟩
      · simp only [h, if_false, val_bind, val_pure]; exact ⟨h1, h2, h3, e0, Nat.zero_le _⟩

theorem Tame.credit_le (h : Tame O env U Q F) : F.credit ≤ env.E * U := h.credit.trans (Nat.mul_le_mul_right _ h.age.le)

/-- **The guard of a phase**: its limit, and what it counts. -/
theorem meter_size (h : Tame O env U Q F) {α : Type} (m : Steps α) {x : α} {u : ℕ} (hu : (meterS (F.credit + F.U) m).val = some (x, u)) : F.credit + F.U ≤ env.E * U ∧ u ≤ env.E * U := by
  have a : F.credit + F.U ≤ env.E * U := by
    have := Nat.mul_le_mul_right U (show F.age + 1 ≤ env.E from h.age)
    rw [Nat.add_mul, Nat.one_mul] at this
    have := h.credit; rw [h.U_eq]; omega
  exact ⟨a, (Guard.meterS_some hu).2.2.1.trans a⟩

/-- **The first state**, on every tape. -/
theorem start_tame (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) :
    Tame O (Env.std n (side n) (2 * own.size) (Odds.drawS a c n bits).val) (cap K e n) (cap K e n) (startF O K e a c bits n own).val := by
  rw [start_val]
  have := Scale.two_le_side n
  exact ⟨rfl, rfl, rfl, Nat.pow_pos (by omega), Nat.zero_le _⟩

/-- **The parameters and the limits.** -/
theorem limits_size (K e : ℕ) {n : ℕ} (hn : 1 ≤ n) : (∀ j ≤ eN, side n ^ j ≤ 2 ^ eN * n) ∧ E⟮side n⟯ * cap K e n ≤ 2 ^ eN * (K * lg n ^ e * n) ∧
    K * lg n ^ e * N⟮side n⟯ ≤ 2 ^ eN * (K * lg n ^ e * n) := by
  have h2 := Scale.two_le_side n
  have h := Scale.pow_side_le hn
  have k : K * lg n ^ e * N⟮side n⟯ ≤ 2 ^ eN * (K * lg n ^ e * n) := (Nat.mul_le_mul_left _ h).trans_eq (by ring)
  refine ⟨fun j hj => (Nat.pow_le_pow_right (by omega) hj).trans h, ?_, k⟩
  refine le_trans (le_of_eq ?_) k
  unfold cap; ring

/-! ### The random words -/

theorem word_any : ∀ (b : ℕ) (l : List Bool), (Odds.wordS b l).val.1 < 2 ^ b
  | 0, _ => by simp [Odds.wordS]
  | b + 1, [] => by simp [Odds.wordS]
  | b + 1, x :: l => by
    have := word_any b l
    simp only [Odds.wordS, val_bind, val_pure, pow_succ]
    split_ifs <;> omega

theorem words_any (b : ℕ) : ∀ (d : ℕ) (l : List Bool), ∀ w ∈ (Odds.wordsS b d l).val, w < 2 ^ b
  | 0, l, w, h => by simp [Odds.wordsS] at h
  | d + 1, l, w, h => by
    simp only [Odds.wordsS, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · exact word_any b l
    · exact words_any b d _ w h

/-- **The random words**, for every list of bits, also of a wrong length. -/
theorem words_size (a c n : ℕ) (bits : List Bool) : ∀ w ∈ (Odds.drawS a c n bits).val, w < 128 * (n + 2) := by
  intro w hw
  rw [Odds.drawS_val] at hw
  refine (words_any _ _ _ w hw).trans_le ?_
  have g : 1 < Odds.gridN n := by unfold Odds.gridN; omega
  have c' := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) g
  have c0 : 0 < Nat.clog 2 (Odds.gridN n) := Nat.clog_pos (by norm_num) g
  have e : 2 ^ Odds.wordBits n = 2 * 2 ^ (Nat.clog 2 (Odds.gridN n)).pred := by
    unfold Odds.wordBits; rw [← pow_succ']; exact congrArg (2 ^ ·) (Nat.succ_pred_eq_of_pos c0).symm
  rw [e]; unfold Odds.gridN at c' ⊢; omega

end RangeLIS.BelowHalf.Frame
