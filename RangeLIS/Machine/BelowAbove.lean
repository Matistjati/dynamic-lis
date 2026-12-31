import RangeLIS.Machine.Later

/-!
# The same run in a setting where larger numbers fit

`Above σ τ`: `τ` is the machine `σ`, but larger numbers fit, and more steps are counted. What runs without an overflow in `σ` runs in the same way in `τ` (`iter_above`).
`big σ c`: above `σ`, all numbers fit, and `c` steps can be counted. So a certificate in `big σ c` says what a program returns if it does not overflow, however expensive it is.

**The machine of the theorem is not such a setting.** `Free'` (all numbers fit, and `lim < L`) holds only in the artificial setting `big`, which occurs only inside the proof of `stop_ev`: in the theorems about the operations it is
neither assumed nor claimed for `σ`. For the machine `σ` itself the conditions `Safe` stay.

This is used for jobs that are stopped (`BelowStop.lean`): no bound for their cost is known on a bad tape.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V State

structure Above (σ τ : Setting) : Prop where
  word : τ.word = σ.word
  tape : τ.tape = σ.tape
  fits : ∀ z, σ.fits z = true → τ.fits z = true
  L : σ.L ≤ τ.L
  lim : σ.lim ≤ τ.lim
  whole : τ.W = τ.L
  slow : τ.Slow 2

/-- All numbers fit, and fewer steps are counted than a word has bits. No machine is like this. (The second part: a number `B` that has been counted has `2 ^ B ≤ 2 ^ (L - 1)`, see `StripBits.lean`.) -/
def Free' (τ : Setting) : Prop := (∀ z, τ.fits z = true) ∧ τ.lim < τ.L

variable {σ τ : Setting}

theorem Above.refl (whole : σ.W = σ.L) (slow : σ.Slow 2) : Above σ σ := ⟨rfl, rfl, fun _ => id, le_rfl, le_rfl, whole, slow⟩

theorem op_above (h : Above σ τ) {k : ℕ} {x v : V} (e : op σ k x = some v) : op τ k x = some v := by
  have put : ∀ z, σ.put z = some v → τ.put z = some v := fun z e => by
    unfold Setting.put at e ⊢
    split_ifs at e with f
    rw [ite_eq_left (h.fits z f)]; exact e
  unfold op at e ⊢
  split at e <;> first | exact put _ e | exact e | (rw [h.tape]; exact e) | (rw [h.word]; exact e)

theorem step_above (h : Above σ τ) {q : State} (e : step σ q ≠ trap) : step τ q = step σ q := by
  unfold step at e ⊢
  split at e <;> try rfl
  rename_i o x s
  cases h1 : op σ o x with
  | none => rw [h1] at e; exact absurd rfl e
  | some v => simp only [op_above h h1]

/-- A run without a trap. -/
theorem iter_above (h : Above σ τ) : ∀ (m : ℕ) {q : State} {v s : V}, (step σ)^[m] q = ret v s → (step τ)^[m] q = ret v s
  | 0, _, _, _, e => e
  | m + 1, q, v, s, e => by
    rw [iter_succ] at e ⊢
    have ne : step σ q ≠ trap := fun e' => by
      rw [e', Function.iterate_fixed (f := step σ) (x := trap) rfl] at e
      cases e
    rw [step_above h ne]
    exact iter_above h m e

/-- Two runs that end on an empty stack have the same result. -/
theorem same_end {q : State} {v w : V} {m n : ℕ} (h : (step σ)^[m] q = ret v bot) (h' : (step σ)^[n] q = ret w bot) : v = w := by
  rcases le_total m n with le | le <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  · rw [Nat.add_comm, Function.iterate_add_apply, h, halt_iter] at h'
    exact (State.ret.inj h').1
  · rw [Nat.add_comm, Function.iterate_add_apply, h', halt_iter] at h
    exact (State.ret.inj h).1.symm

/-- The result is the same in `σ` and in `τ`. -/
theorem Ev.above_eq (h : Above σ τ) {p u v w : V} {t t' : ℕ} (e : Ev σ p u v t) (e' : Ev τ p u w t') : v = w := by
  obtain ⟨m, _, h1⟩ := e bot
  obtain ⟨n, _, h2⟩ := e' bot
  exact same_end (iter_above h m h1) h2

theorem big_slow (a c L : ℕ) : (a + c) * 2 ^ (8 * 2) ≤ 2 ^ (L + a + c + 16 - 1 + 1) := by
  have h : a + c < 2 ^ (a + c) := Nat.lt_two_pow_self
  calc (a + c) * 2 ^ (8 * 2) ≤ 2 ^ (a + c) * 2 ^ (8 * 2) := Nat.mul_le_mul_right _ h.le
    _ = 2 ^ (a + c + 16) := by rw [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- All numbers fit, and `c` more steps can be counted. -/
def big (σ : Setting) (c : ℕ) : Setting where
  L := σ.L + σ.lim + c + 17
  W := σ.L + σ.lim + c + 17
  lim := σ.lim + c
  one := by omega
  lim_pos := by have := σ.lim_pos; omega
  lim_le := by
    have h := big_slow σ.lim c σ.L
    have h2 : (σ.lim + c) * 1 ≤ (σ.lim + c) * 2 ^ (8 * 2) := Nat.mul_le_mul_left _ (by norm_num)
    refine (by omega : σ.lim + c ≤ _).trans (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  fits _ := true
  tape := σ.tape
  pos := by have := σ.pos; omega
  small _ _ := rfl
  down _ _ _ _ := rfl
  word := σ.word

theorem big_free (σ : Setting) (c : ℕ) : Free' (big σ c) := ⟨fun _ => rfl, by change σ.lim + c < σ.L + σ.lim + c + 17; omega⟩

theorem big_lim (σ : Setting) (c : ℕ) : c ≤ (big σ c).lim := Nat.le_add_left _ _

theorem big_above (σ : Setting) (c : ℕ) : Above σ (big σ c) :=
  ⟨rfl, rfl, fun _ _ => rfl, by change σ.L ≤ σ.L + σ.lim + c + 17; omega, Nat.le_add_right _ _, rfl,
    ⟨le_rfl, (big_slow σ.lim c σ.L).trans (Nat.pow_le_pow_right (by norm_num) (by change _ ≤ σ.L + σ.lim + c + 17 - 1; omega))⟩⟩

end RangeLIS.Machine
