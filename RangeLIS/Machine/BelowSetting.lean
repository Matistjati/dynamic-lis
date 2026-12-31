import RangeLIS.Machine.BelowStep
import RangeLIS.Machine.HeapMatch

/-!
# The setting for the third theorem exists

`exists_tight`: for every machine `M` of `Statement.lean` with words of at least 1024 bits, and with no number above `2 ^ (L - 1)` on its tape, there is a setting that matches `M`, is `Tight`, has `W = L`, and
satisfies `Slow r` and `Room Q`; it reads the whole tape of `M`. In `BelowHalfLIS` the tape has only the numbers 0 and 1, and is empty for the operations (`exists_tight_bits`).

NOT said: that the conditions `Safe` of a program hold in this setting.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V

/-- As `Sim.ofMachine`, but only the numbers up to `2 ^ (L - 1)` fit. -/
def tightOf (M : Final.Machine) (lim : ℕ) (big : 1024 ≤ M.L) (h1 : 1 ≤ lim) (h2 : lim ≤ 2 ^ (M.L - 1)) : Setting where
  L := M.L
  W := M.L
  lim := lim
  one := by omega
  lim_pos := h1
  lim_le := h2
  fits z := decide (z.natAbs ≤ 2 ^ (M.L - 1))
  tape i := (M.tape[i]?).map fun k : ℕ => (k : ℤ)
  pos := big
  small _ hz := decide_eq_true hz
  down _ _ hyz hz := decide_eq_true (hyz.trans (of_decide_eq_true hz))

theorem exists_tight (M : Final.Machine) (big : 1024 ≤ M.L) (tape : ∀ k ∈ M.tape, k ≤ 2 ^ (M.L - 1)) (lim r Q : ℕ) (h1 : 1 ≤ lim) (h2 : lim ≤ 2 ^ (M.L / 2)) (hr : 16 * r + 4 ≤ M.L)
    (hQ : (Q + 1) * M.L ≤ 2 ^ (M.L / 2 - 1)) :
    ∃ σ : Setting, Sim.Matches σ M ∧ Tight σ ∧ σ.W = σ.L ∧ σ.lim = lim ∧ σ.Slow r ∧ σ.Room Q ∧ ∀ i, σ.tape i = (M.tape[i]?).map fun k : ℕ => (k : ℤ) := by
  refine ⟨tightOf M lim big h1 (h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))), ⟨rfl, rfl, fun z h => ?_, fun _ _ h => Option.map_eq_some_iff.1 h⟩,
    ⟨fun z h => of_decide_eq_true h, fun i z h => ?_⟩, rfl, rfl, ⟨le_rfl, ?_⟩, ⟨?_, rfl⟩, fun _ => rfl⟩
  · exact (of_decide_eq_true h : z.natAbs ≤ _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact tape k (List.mem_of_getElem? hk)
  · change lim * 2 ^ (8 * r) ≤ 2 ^ (M.L - 1)
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · change (Q + 1) * M.L * lim ≤ 2 ^ (M.L - 1)
    refine (Nat.mul_le_mul hQ h2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The two tapes of `BelowHalfLIS` are allowed. -/
theorem exists_tight_bits (L : ℕ) (bits : List Bool) : ∀ k ∈ bits.map Bool.toNat, k ≤ 2 ^ (L - 1) := fun k hk => by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hk
  exact (by cases b <;> decide : b.toNat ≤ 1).trans Nat.one_le_two_pow

end RangeLIS.Machine
