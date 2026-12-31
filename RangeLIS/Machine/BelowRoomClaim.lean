import RangeLIS.Machine.BelowRoomPlay

/-!
# The third theorem on the machine with pairs, and the conditions of its programs

`BelowHalfLIS`: the statement. It uses only definitions of `Statement.lean`; all other imports of this file are for `SafeOk`. It is proved in `BelowJoin.lean` (`below_lis`). This file has only definitions.

`SafeOk K e a c G`: the conditions `Safe` of the three translated programs hold in the runs that the theorem is about, if `lim ≥ 2 ^ (G · bits)`. It is asked only
* for a `Tight` setting without a tape, with `W = L`, `Slow 2`, and room for the constants;
* for a state after assignments in range with values up to `B`, that is stored in the machine (so its numbers fit), and an operation in range.
No condition about a cost is left: the costs come from the counted theorem. `below_half` (`BelowRoom.lean`): the theorem follows from `SafeStmt`; `safe_stmt` (`BelowJoin.lean`) proves `SafeStmt`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowRoom

open RangeLIS.BelowHalf.Odds (numBits)
open Final (Tree Op Play Amortised Correct bits)

/-- **Third theorem.** Range LIS with both operations in `n^(4/9)` steps up to logarithms, for arrays without empty cells; fair bits, which only preprocessing reads. The factor is `b = C · bits ^ k`; words have `W · bits` bits.
**On every tape**, for any number of operations, also after wrong answers: at every moment at most `n b` pairs can be reached from the registers (`Within`); preprocessing takes at most `n b` steps; every single query takes at most
`n^(4/9) b` steps, and in every prefix of the run the assignments take together at most so many times their number. **For each fixed array and policy**, with probability at least `1 - (64 (n + 2))^(-(c + 1))` all answers to the
first `n ^ a` operations are right, in a run with these same bounds. The programs and `W`, `C`, `k` depend only on `a` and `c`.

* **It is about growth only.** `n^(4/9) b < n` means `n > b^(9/5)`. For the `k = 214` of the proof and `B = n` this would be so only from about `n = 2^4699` on if `C` were 1. `C` and `k` exist, their values are not in the statement (`Third.heap_numbers` in `RamBelowNumbers.lean` has them).
* The space counts pairs that can be reached, not addresses: a dead pair has to be used again.
* The policy chooses each operation from the answers so far, and sees nothing else: no times, no memory, not the tape. -/
def BelowHalfLIS : Prop :=
  ∀ a c : ℕ, ∃ (init prog : Tree) (W C k : ℕ), ∀ (n B : ℕ) (A : List ℤ) (policy : List ℤ → Op), A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ ∀ x, policy seen ≠ .assign x none) →
    let b := C * bits n B ^ k
    let r := 512 * (2 * a + c + 12) * bits n B ^ 2
    let play := fun (ω : Fin r → Bool) => Play (W * bits n B) ((List.ofFn ω).map Bool.toNat) [] init prog (.num B) (A.map some) policy (n * b) (n * b)
    (∀ ω s, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es) ∧
    (1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1)) * 2 ^ r ≤ Nat.card {ω : Fin r → Bool // ∀ s ≤ n ^ a, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es ∧ Correct Final.answer (A.map some) es}

/-- What the setting must have room for. -/
noncomputable def topQ (K e a c : ℕ) : ℕ := opQ K e a c + C.RangeLIS.BelowHalf.Frame.Layers.startG.room

/-- What is known of the setting. -/
structure Wide (σ : Setting) (K e a c G n B : ℕ) : Prop where
  tight : Tight σ
  whole : σ.W = σ.L
  slow : σ.Slow 2
  room : σ.Room (topQ K e a c)
  none : ∀ i, σ.tape i = none
  /-- every number that is polynomial in `n + B` fits, and can be counted; `G` is chosen after `K e a c` -/
  big : 2 ^ (G * bits n B) ≤ σ.lim

/-- **The conditions of the three programs** in the runs of the theorem. -/
structure SafeOk (K e a c G : ℕ) : Prop where
  start : ∀ (σ : Setting) (n B : ℕ) (ω : List Bool) (A : List ℤ), Wide σ K e a c G n B → A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) → ω.length = numBits a c n →
    C.RangeLIS.BelowHalf.Frame.Layers.startG.Safe σ K e a c ω A
  assign : ∀ (σ : Setting) (n B : ℕ) (ω : List Bool) (A : List ℤ), Wide σ K e a c G n B → A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) → ω.length = numBits a c n →
    ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < n ∧ |x.2| ≤ B) → (∃ w, Below.StateR σ (stateAt K e a c ω A as) w) → ∀ (x : ℕ) (v : ℤ), x < n → |v| ≤ B →
      Below.AssignSafe σ K e a c (stateAt K e a c ω A as) x v
  ask : ∀ (σ : Setting) (n B : ℕ) (ω : List Bool) (A : List ℤ), Wide σ K e a c G n B → A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) → ω.length = numBits a c n →
    ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < n ∧ |x.2| ≤ B) → (∃ w, Below.StateR σ (stateAt K e a c ω A as) w) → ∀ l r : ℕ, l ≤ n → r < n →
      Below.AskSafe σ K e a c (stateAt K e a c ω A as) l r

/-- For all constants of the limits. -/
def SafeStmt : Prop := ∀ K e a c : ℕ, ∃ G, SafeOk K e a c G

end RangeLIS.Machine.BelowRoom
