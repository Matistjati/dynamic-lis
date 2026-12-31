import RangeLIS.Machine.CubeFinalTape
import RangeLIS.Machine.CubeRoomReal

/-!
# The hypotheses of `StartOk` can hold on a real machine

`setting_of`: for each tape of the theorem there is a setting that matches the machine with this tape and the word size of the theorem, with `Wide` and with the words that the programs read (`OnTape`).
`start_possible`: for every array of at least two cells, every `B` and every `q ≥ 9` there is a tape such that **all** hypotheses of `StartOk` hold together, on the machine of the theorem. So `StartOk` is not empty. That it is
true is `start_ok` in `CubeFinalJoin.lean`. (`step_possible` in `CubeFinalStep.lean` is the same for `StepOk`.)
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side)
open DirectLIS (repetitions Fixed.Supports Fixed.history Fixed.head_history)
open Final (bits)

variable {n q : ℕ}

theorem word_large (hn : 2 ≤ n) (B : ℕ) : 2000 ≤ (1000 + q) * bits n B := by
  calc 2000 ≤ (1000 + q) * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (two_le_bits hn)

/-- On a machine some number does not fit: `2 ^ L`. -/
theorem matches_real {σ : Setting} {M : Final.Machine} (h : Sim.Matches σ M) : ∃ y : ℤ, σ.fits y = false :=
  ⟨2 ^ M.L, Bool.eq_false_iff.2 fun e => absurd (h.fits _ e) (by rw [Int.natAbs_pow]; exact lt_irrefl _)⟩

theorem setting_of {B r : ℕ} (hn : 2 ≤ n) (ω : Fin r → Fin (2 ^ ((1000 + q) * bits n B))) (hR : repetitions (n + 3) q ≤ r) :
    ∃ σ : Setting, Sim.Matches σ ⟨(1000 + q) * bits n B, tapeOf ω⟩ ∧ Wide σ n B q ∧ OnTape σ (repetitions (n + 3) q) (wordsOf ω) := by
  have L1 := word_large (q := q) hn B
  obtain ⟨σ, ag, whole, lim, slow, room, fits, read⟩ := CubeRoom.setting_full ⟨(1000 + q) * bits n B, tapeOf ω⟩ (by change 1872 ≤ (1000 + q) * bits n B; omega)
    (2 ^ ((1000 + q) * bits n B / 2)) (Nat.one_le_two_pow) le_rfl
  refine ⟨σ, ag, ⟨whole, slow, room, ?_, fun z hz => fits z (hz.trans_le ?_), matches_real ag⟩, fun i hi => read i _ (read_tape ω (hi.trans_le hR)).1, fun i hi => fits _ ?_⟩
  · rw [lim]; exact big_lim hn B q
  · rw [lim, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ 2)
  · rw [(read_tape ω (hi.trans_le hR)).2, Int.natAbs_natCast]
    exact (ω ⟨i, _⟩).isLt

/-- **All hypotheses of `StartOk` together.** -/
theorem start_possible (hn : 2 ≤ n) (B : ℕ) (hq : 9 ≤ q) (a₀ : DynLIS.Arr) (hN : a₀.length = n) :
    ∃ (tape : List ℕ) (σ : Setting) (words : ℕ → ℕ) (As : Finset DynLIS.Arr), (∀ z ∈ tape, z < 2 ^ ((1000 + q) * bits n B)) ∧ Sim.Matches σ ⟨(1000 + q) * bits n B, tape⟩ ∧ Wide σ n B q ∧
      OnTape σ (repetitions (n + 3) q) words ∧ a₀ ∈ As ∧ Fixed.Supports (side (n + 3)) 1 n As (CubeRoom.table words (side (n + 3)) (repetitions (n + 3) q)) := by
  obtain ⟨e, rfl⟩ : ∃ e, q = 2 * 0 + (e + 1) + 8 := ⟨q - 9, by omega⟩
  have h := good_tapes 0 (e + 1) a₀ hN hn B (fun _ => (0, 0)) (s := 1) (by simp)
  have half : (0 : ℝ) < 1 - 1 / (n : ℝ) ^ (e + 1) := by
    have n2 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have h : (1 : ℝ) < (n : ℝ) ^ (e + 1) := one_lt_pow₀ n2 (Nat.succ_ne_zero e)
    rw [sub_pos, div_lt_one (zero_lt_one.trans h)]; exact h
  have pos := (mul_pos half (by positivity)).trans_le h
  obtain ⟨⟨ω, good⟩⟩ := (Nat.card_pos_iff.1 (Nat.cast_pos.1 pos)).1
  obtain ⟨σ, ag, w, tape⟩ := setting_of (q := 2 * 0 + (e + 1) + 8) hn ω (tape_room hn B _).1
  refine ⟨tapeOf ω, σ, wordsOf ω, _, fun z hz => ?_, ag, w, tape, Fixed.head_history _ _ _ _, good⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
  exact y.isLt

end RangeLIS.Machine.CubeFinal
