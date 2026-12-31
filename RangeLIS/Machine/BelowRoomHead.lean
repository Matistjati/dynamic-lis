import RangeLIS.Machine.BelowTape

/-!
# The start: the array and the random bits are read

`headG a c T A`: from the array as `Statement.lean` gives it (each cell may be empty) the list of its numbers, and the first `numBits a c n` bits of the tape. The machine that runs the operations has no tape in `BelowHalfLIS`, and
the state is right for a setting without one; so the tape is read here, before the structure is built. `withTape σ bits`: the setting `σ` with these bits on its tape; what runs in `σ` runs there in the same way (`Ev.tape`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.BelowHalf.Frame.Layers

open Steps
open SqrtIndel (digitsS digitsS_spec)
open Odds (numBits numDraws wordBits size_eq)

/-- The numbers in the cells. -/
def valsS : List (Option ℤ) → Steps (List ℤ)
  | [] => do tick; return []
  | o :: l => do
    tick
    let r ← valsS l
    match o with
    | none => return 0 :: r
    | some v => return v :: r

def headG (a c : ℕ) (T : Tape) (A : List (Option ℤ)) : Steps (List Bool × List ℤ) := do
  tick
  let l ← valsS A
  let n ← lenS l 0
  let b ← digitsS (64 * n + 127)
  let bits ← readBits T (8 * ((2 * a + c + 12) * b) * b) []
  return (bits, l)

theorem valsS_spec : ∀ A : List ℤ, (valsS (A.map some)).val = A ∧ (valsS (A.map some)).cost = A.length + 1
  | [] => ⟨rfl, rfl⟩
  | v :: A => by
    obtain ⟨h1, h2⟩ := valsS_spec A
    simp only [List.map_cons, valsS, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.length_cons]
    exact ⟨trivial, by omega⟩

theorem headG_spec (a c : ℕ) (T : Tape) (A : List ℤ) (h : numBits a c A.length ≤ T.bits.length) : (headG a c T (A.map some)).val = (T.bits.take (numBits a c A.length), A) ∧
    (headG a c T (A.map some)).cost = 2 * A.length + numBits a c A.length + (digitsS (64 * A.length + 127)).cost + 4 := by
  obtain ⟨h1, h2⟩ := valsS_spec A
  simp only [headG, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, (lenS_spec A 0).1, (lenS_spec A 0).2, (digitsS_spec _).1, Nat.zero_add, size_eq, bits_eq, readBits_cost]
  rw [readBits_val T _ _ h, List.append_nil]
  exact ⟨rfl, by omega⟩

end RangeLIS.BelowHalf.Frame.Layers

open RangeLIS.BelowHalf.Frame.Layers

auto valsS
auto headG

namespace RangeLIS.Machine

open V State

/-! ### A setting and its tape -/

structure Wider (σ τ : Setting) : Prop where
  word : τ.word = σ.word
  tape : ∀ i z, σ.tape i = some z → τ.tape i = some z
  fits : ∀ z, σ.fits z = true → τ.fits z = true

variable {σ τ : Setting}

theorem op_wider (h : Wider σ τ) {k : ℕ} {x v : V} (e : op σ k x = some v) : op τ k x = some v := by
  have put : ∀ z, σ.put z = some v → τ.put z = some v := fun z e => by
    unfold Setting.put at e ⊢
    split_ifs at e with f
    rw [ite_eq_left (h.fits z f)]; exact e
  unfold op at e ⊢
  split at e <;> first | exact put _ e | exact e | (rw [h.word]; exact e) | (obtain ⟨z, e1, e2⟩ := Option.map_eq_some_iff.1 e; exact Option.map_eq_some_iff.2 ⟨z, h.tape _ _ e1, e2⟩)

theorem step_wider (h : Wider σ τ) {q : State} (e : step σ q ≠ trap) : step τ q = step σ q := by
  unfold step at e ⊢
  split at e <;> try rfl
  rename_i o x s
  cases h1 : op σ o x with
  | none => rw [h1] at e; exact absurd rfl e
  | some v => simp only [op_wider h h1]

theorem iter_wider (h : Wider σ τ) : ∀ (m : ℕ) {q : State} {v s : V}, (step σ)^[m] q = ret v s → (step τ)^[m] q = ret v s
  | 0, _, _, _, e => e
  | m + 1, q, v, s, e => by
    rw [iter_succ] at e ⊢
    have ne : step σ q ≠ trap := fun e' => by
      rw [e', Function.iterate_fixed (f := step σ) (x := trap) rfl] at e
      cases e
    rw [step_wider h ne]
    exact iter_wider h m e

/-- With more on the tape, and more numbers that fit, a run that needs neither is the same. -/
theorem Ev.wider (h : Wider σ τ) {c x v : V} {t : ℕ} (e : Ev σ c x v t) : Ev τ c x v t := fun s => let ⟨m, hm, e⟩ := e s; ⟨m, hm, iter_wider h m e⟩

/-- The setting with these bits on the tape. -/
def withTape (σ : Setting) (bits : List Bool) : Setting := { σ with tape := fun i => (bits[i]?).map fun b => if b then 1 else 0 }

theorem withTape_wider (bits : List Bool) (h : ∀ i, σ.tape i = none) : Wider σ (withTape σ bits) := ⟨rfl, fun i z e => (by rw [h i] at e; cases e), fun _ => id⟩

theorem withTape_matches {L : ℕ} (bits : List Bool) (ag : Sim.Matches σ ⟨L, []⟩) : Sim.Matches (withTape σ bits) ⟨L, bits.map Bool.toNat⟩ :=
  ⟨ag.word, ag.ten, ag.fits, fun i z e => by
    obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.1 e
    refine ⟨b.toNat, by simp [h1], ?_⟩
    rw [← h2]; cases b <;> rfl⟩

theorem no_tape {L : ℕ} (ag : Sim.Matches σ ⟨L, []⟩) (i : ℕ) : σ.tape i = none := by
  cases h : σ.tape i with
  | none => rfl
  | some z => obtain ⟨k, h1, _⟩ := ag.tape i z h; simp at h1

end RangeLIS.Machine

namespace RangeLIS.Machine.BelowRoom

open RangeLIS.SqrtIndel (digitsS digitsS_spec)
open RangeLIS.BelowHalf.Odds (numBits numDraws wordBits size_eq)

variable {σ : Setting}

theorem fits_lim {z : ℕ} (h : z ≤ σ.lim) : σ.fits z := σ.small _ (by rw [Int.natAbs_natCast]; exact h.trans σ.lim_le)

theorem digits_le (n : ℕ) : (digitsS n).val ≤ n := by
  rw [(digitsS_spec n).1]
  exact Nat.size_le.2 Nat.lt_two_pow_self

/-- **The conditions of this part hold**, if the number of bits, and a multiple of the length, can be counted. -/
theorem head_safe {a c : ℕ} {T : Tape} {A : List ℤ} (long : numBits a c A.length ≤ T.bits.length) (le : numBits a c A.length + 64 * A.length + 127 ≤ σ.lim) :
    C.RangeLIS.BelowHalf.Frame.Layers.headG.Safe σ a c T (A.map some) := by
  have w1 : 1 ≤ wordBits A.length := by rw [← size_eq]; exact Nat.size_pos.2 (by omega)
  have w2 : 8 * ((2 * a + c + 12) * wordBits A.length) * wordBits A.length = numBits a c A.length := rfl
  have w3 : 8 * ((2 * a + c + 12) * wordBits A.length) ≤ numBits a c A.length := by rw [← w2]; exact Nat.le_mul_of_pos_right _ w1
  have w4 : 2 * a + c + 12 ≤ (2 * a + c + 12) * wordBits A.length := Nat.le_mul_of_pos_right _ w1
  have v1 := (valsS_spec A).1
  have v2 : (lenS A 0).val = A.length := by rw [(lenS_spec A 0).1, Nat.zero_add]
  have v3 : (digitsS (64 * A.length + 127)).val = wordBits A.length := by rw [(digitsS_spec _).1, size_eq]
  refine ⟨?_, ?_, ?_, ?_, fits_lim (by omega), fits_lim (by omega), fits_lim (by omega), ?_, ?_, ?_, ?_⟩
  · rintro x rfl
    rw [v1]
    refine ⟨fun l k => k + l.length ≤ A.length, by simp, fun l k h => ⟨?_, ?_⟩⟩ <;> rintro x xs rfl <;> simp only [List.length_cons] at h
    · change k + 1 + xs.length ≤ _; omega
    · exact fits_lim (by omega)
  all_goals
    rintro x rfl y rfl
    rw [v1, v2]
  · exact fits_lim (by omega)
  · exact fits_lim (by omega)
  · refine ⟨fun n => n ≤ 64 * A.length + 127, le_rfl, fun n h => ⟨fun _ => (Nat.div_le_self _ _).trans h, ?_⟩⟩
    rintro h0 x rfl
    have := digits_le (n / 2)
    exact fits_lim (by omega)
  all_goals
    rintro z rfl
    rw [v3]
  · exact fits_lim (by omega)
  · exact fits_lim (by omega)
  · exact fits_lim (by omega)
  · refine ⟨fun T' i _ => i ≤ T'.bits.length, long, fun T' i _ h => ⟨?_, ?_⟩⟩ <;> rintro x rfl <;> omega

end RangeLIS.Machine.BelowRoom
