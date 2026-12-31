import RangeLIS.Machine.HeapDefs
import RangeLIS.Machine.Cert

/-!
# Every machine of `Statement.lean` is the machine of some certificates

`Matches σ M`: the setting `σ` of the tree machine and the heap machine `M` have the same word size, the same numbers fit, and they read the same tape.
`exists_matches`: for every `M` with words of at least 1024 bits there is such a setting, also when the tape is empty; and it satisfies what the rules for deferred work
and for logarithms ask for (`Slow`, `Room`), for every number of counted steps up to `2 ^ (L / 2)`. So theorems with the hypothesis `Matches σ M` are not empty.
`Matches.prim`: then the primitive operations agree.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Sim

open V
open Final (Word)

structure Matches (σ : Setting) (M : Final.Machine) : Prop where
  word : σ.L = M.L
  ten : σ.word = M.L
  fits : ∀ z : ℤ, σ.fits z = true → z.natAbs < 2 ^ M.L
  tape : ∀ (i : ℕ) (z : ℤ), σ.tape i = some z → ∃ k : ℕ, M.tape[i]? = some k ∧ (k : ℤ) = z

/-- The setting of `M`. `W` and `lim` are not parts of the machine: the time for a counted step, and how many steps are counted at most. -/
def ofMachine (M : Final.Machine) (W lim : ℕ) (big : 1024 ≤ M.L) (hW : 1 ≤ W) (h1 : 1 ≤ lim) (h2 : lim ≤ 2 ^ (M.L - 1)) : Setting where
  L := M.L
  W := W
  lim := lim
  one := hW
  lim_pos := h1
  lim_le := h2
  fits z := decide (z.natAbs < 2 ^ M.L)
  tape i := (M.tape[i]?).map fun k : ℕ => (k : ℤ)
  pos := big
  small _ hz := decide_eq_true (hz.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  down _ _ hyz hz := decide_eq_true (hyz.trans_lt (of_decide_eq_true hz))

theorem ofMachine_matches (M : Final.Machine) (W lim : ℕ) (big : 1024 ≤ M.L) (hW : 1 ≤ W) (h1 : 1 ≤ lim) (h2 : lim ≤ 2 ^ (M.L - 1)) :
    Matches (ofMachine M W lim big hW h1 h2) M where
  word := rfl
  ten := rfl
  fits _ h := of_decide_eq_true h
  tape _ _ h := Option.map_eq_some_iff.1 h

/-- **Not empty**, and with room for deferred work: `r` layers with the constant `Q`. -/
theorem exists_matches (M : Final.Machine) (big : 1024 ≤ M.L) (lim r Q : ℕ) (h1 : 1 ≤ lim) (h2 : lim ≤ 2 ^ (M.L / 2)) (hr : 16 * r + 4 ≤ M.L)
    (hQ : (Q + 1) * M.L ≤ 2 ^ (M.L / 2 - 1)) : ∃ σ : Setting, Matches σ M ∧ σ.W = σ.L ∧ σ.lim = lim ∧ σ.Slow r ∧ σ.Room Q := by
  refine ⟨_, ofMachine_matches M M.L lim big (by omega) h1 (h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))), rfl, rfl, ⟨le_rfl, ?_⟩, ⟨?_, rfl⟩⟩
  · change lim * 2 ^ (8 * r) ≤ 2 ^ (M.L - 1)
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · change (Q + 1) * M.L * lim ≤ 2 ^ (M.L - 1)
    refine (Nat.mul_le_mul hQ h2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The primitive operations agree. -/
theorem Matches.prim {σ : Setting} {M : Final.Machine} (m : Matches σ M) {s : Final.State} {k : ℕ} {w : Word} {x v : V} (r : Rep s.heap w x)
    (e : op σ k x = some v) : ∃ u, Final.prim M s k w = some u ∧ Rep s.heap u v := by
  have num : ∀ {a b z : ℤ} {p : ℕ}, w = .ptr p → s.heap[p]? = some (.num a, .num b) → (k : ℤ) ≠ 0 → (k : ℤ) ≠ 10 → (k : ℤ) ≠ 9 → (k : ℤ) ≠ 1 → (k : ℤ) ≠ 2 →
      Final.arith k a b = some z → z.natAbs < 2 ^ M.L → Final.prim M s k w = some (.num z) := by
    rintro a b z p rfl h k0 k10 k9 k1 k2 e f
    have g : s.get (.ptr p) = some (.num a, .num b) := h
    simp only [Final.prim, g, k0, k10, k9, k1, k2, e, f, ite_true, ite_false, Option.bind_eq_bind, Option.bind_some]
    rfl
  have one : 1 < 2 ^ M.L := by
    have h := σ.pos
    rw [m.word] at h
    exact Nat.one_lt_two_pow (by omega)
  unfold op at e
  split at e
  · cases e; exact ⟨w, by simp [Final.prim], r⟩
  · obtain ⟨p, u, u', rfl, h1, h2, h3⟩ := r
    cases e
    have g : s.get (.ptr p) = some (u, u') := h1
    exact ⟨u, by simp [Final.prim, g], h2⟩
  · obtain ⟨p, u, u', rfl, h1, h2, h3⟩ := r
    cases e
    have g : s.get (.ptr p) = some (u, u') := h1
    exact ⟨u', by simp [Final.prim, g], h3⟩
  case h_10 a =>
    cases show w = .num a from r
    obtain ⟨z, h1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨i, h2, rfl⟩ := m.tape _ _ h1
    exact ⟨.num i, by simp [Final.prim, h2], rfl⟩
  case h_11 => cases e; exact ⟨.num σ.word, by simp [Final.prim, m.ten], rfl⟩
  case h_12 => cases e
  all_goals
    obtain ⟨p, _, _, hw, h1, rfl, rfl⟩ := r
    first
      | unfold Setting.put at e
        split_ifs at e with f
        cases e
        exact ⟨_, num hw h1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl (m.fits _ f), rfl⟩
      | cases e
        exact ⟨_, num hw h1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by split_ifs <;> simp [one]), rfl⟩

end RangeLIS.Machine.Sim
