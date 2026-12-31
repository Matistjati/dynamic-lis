module

public import RangeLIS.BelowHalf.Final
public import RangeLIS.BelowHalf.HeadOdds

/-!
# Exact range LIS under assignments with both operations in `n^(4/9)` times powers of logarithms, so below `√n`

**The problem.** An array `A` of `n ≥ 1` integers, positions from 0, repetitions allowed, **no empty cells**. `assign p v` sets `A[p] := v` for `p < n`. `ask l r` asks for the length of
a longest **strictly** increasing subsequence of `A[l], …, A[r]`, **both ends included**, for `l ≤ n` and `r < n`; it is `0` for `l > r`. The right answers are those of
`rangeLis`, by brute force.

**The program** is `rangeLisS K e a c` (`RangeLIS/BelowHalf/FinalDefs.lean`, with a table of its parts), one for all `n`: a sorted file of the values and a sampled index for its grid. It
gets fair bits (the tape), `numBits a c n` many, and reads them once, in preprocessing. `a` and `c` are fixed in advance: `n ^ a` bounds the number of operations, `(64 (n + 2)) ^ (-(c + 1))`,
so less than `n ^ (-c)`, the error. `K` and `e` are the constant and the power of the logarithm in the limits after which an operation is stopped. They depend on `a` and `c` only. The theorem says that
they exist; the proof computes them from the prices of the parts.

**The adversary.** A `Policy` chooses the next request, or stops, from **all earlier replies**. It is any function, chosen when the array, the program and all constants are known, but not
the tape. It sees no running times and no memory. With coins: it draws `g` and plays `π g`; the coins are independent of the tape.

**What is proved** (`BelowHalf`, below; there is no hypothesis). For all `a`, `c` there are numbers `K`, `e`, `C`, `p`, such that for **every** `n ≥ 1` and every array, with
`Λ = C (⌊log₂ (n + 2)⌋ + 1) ^ p`:
1. The tape has at most `Λ` bits.
2. On **every** tape, against every policy, for any number of operations, also after wrong answers: preprocessing takes at most `Λ n` steps; in **every prefix** of the run the assignments
   take together at most their number times **`Λ n^(4/9)`**, so preprocessing pays for nothing later; **every single query** takes at most **`Λ n^(4/9)`**. Both also with
   **`C n^(17/36)`**, without logarithms; `17/36 = 1/2 - 1/36`. The memory is **never** more than `Λ n`: after every operation, and at every moment of the next one (see "Memory").
3. With probability at least `1 - (64 (n + 2)) ^ (-(c + 1))` over the tape **all** answers in **all** runs of at most `n ^ a` operations against the policy are right: one bad event for all lengths.
   This says something also for `n = 1` and `c = 0`: then it is `1 - 1/192`. 4. The same if the adversary has coins.

The constants come before the array, `n`, the policy and the tape, and the program does not depend on `n`. An assignment has no bound of its own: some build an epoch anew.

**What a reader has to read,** besides this file: `RangeLIS/BelowHalf/Service.lean` (requests, `Policy`, `ideal`, `Service`, `play`, the two accounts, `Exact`); `lis` and `rangeLis` in
`RangeLIS/Spec.lean`; `prob` in `RangeLIS/Headline/Model.lean`; `numBits` and `tapes` in `OddsTape.lean`; for the memory `Remembers` and `During` (`FrameReach.lean`),
`Stored` and `goF` (`FrameSpace.lean`); the cost model `RangeLIS/CostModel.lean` with `COST_MODEL.md`. **And the program.** The conclusion alone is worth nothing: brute force that says that it costs
nothing satisfies 1 to 4 (`free_ok` in `Tests/Lib/BelowHeadKit.lean`). That the steps are those of the work is not in the statement; `Checks/Charges.lean` has to check it for
`rangeLisS`. `Tests/BelowHead.lean` proves that programs which are wrong, or count and are slow,
do **not** satisfy the statement.

**What a reader takes on trust.**
* **The inputs are words.** The theorem holds for integers of any length in the array and in `assign`, and the program does not look at their length. For a word RAM it is a statement about values
  of `O(log n)` bits; for longer values, storing, copying and comparing one must be a unit.
* **All numbers that the program makes have `O(log n)` bits.** (Values are only compared and copied.) This carries weight: arithmetic is free in the cost model for numbers of any size, and with
  numbers of `n` bits a program could do much more in one step than a word RAM. For what is **stored** between two operations there is a theorem of its own, `Frame.stored_small`
  (`BelowHalf/SizeClosed.lean`, with the list of the numbers in `SizeWords.lean`): on every tape, against every policy, after any number of operations, at most `2 ^ 64 (n + 2) ^ 5`, and
  `2 ^ 9 K (lg n) ^ e n` for the limits and the credit. The insides of the short and leg indices of `CubeBlock` are in it (list in
  `CubeBlock/SizeNums.lean`); for the two functions `p`, `q` of a strip it says that they behave as one of three programs that have captured small numbers. It does not cover the lengths of
  lists, nor numbers that exist only during an operation: these were only read. `Checks/Charges.lean` does not look at sizes.
* **A call can be interrupted.** Two places use `Corridor/Later.lean`: `stopS` and `meterS` (`Guard.lean`) stop a phase, a query or the construction of an epoch when a limit is reached. In Lean
  the call gives its result and its number of steps together, and the limit is compared afterwards; a machine has to count while it works and to stop **inside** the call, also inside a pass over
  a list or an imported routine, after a constant times the limit. Nothing is resumed here. After a stop nobody reads what was
  written, since the sampled index is given up. An array that was written to is not used again in its old state. (If it were, balanced trees in place of the arrays would cost one more
  logarithm, no more.)
* **Memory** (`Stores`). Formal is a bound for a sum. Between two operations: the cells of the file, of the mirror and of the words, and for the sampled index the steps that made it, those of the
  present epoch and of the one before. That nothing older is stored is a part of the theorem (`Stored`). In a query: this sum and all steps of the query. In an assignment: this sum and all
  steps of the file; then, for each phase of the index, the sum as it is before this phase, all steps of the file, and all steps of the phase. So the epochs that an assignment begins and
  ends on its way are covered. In preprocessing: its steps. On trust: a step makes at most a constant number of words, arrays are written in place, and what is not in the sum any more (the
  scratch of finished operations, older epochs) is used again. The state of a leaf contains functions
  (`p` and `q` of `Strip` in `CubeBlock/StripStat.lean`: how the two cuts at the sides of a strip are read); that they keep nothing alive but data of their own strip is by reading.

**What the bound means.** It is about growth. The proof gives a `C` of at least `2 ^ 91`, whatever the parts are, so `C n^(17/36)` is below `n` at best from about `n = 2 ^ 173` on.

**Not in the theorem:** a bound for a single assignment; more than `n ^ a` operations, for the answers; an adversary that sees running times; requests out of range; empty cells.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Headline

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Odds (tapes numBits numBits_le)

/-! ### The statement -/

/-- In the run `L` the assignments of every prefix take at most `U` steps on average, and every single query takes at most `U`. -/
def Below (U : ℝ) (L : List Event) : Prop :=
  (∀ i, (updSteps (L.take i) : ℝ) ≤ numUpd (L.take i) * U) ∧ ∀ x ∈ askSteps L, (x : ℝ) ≤ U

/-- **What is claimed of the program `S`**, for at most `n ^ a` operations and error `(64 (n + 2)) ^ (-(c + 1))`.
`stores bits A π s M`: at most `M` words are stored after `s` requests, and at every moment of the next one. -/
def BelowHalfFor (a c : ℕ) (S : Service (List Bool)) (stores : List Bool → List ℤ → Policy → ℕ → ℕ → Prop) : Prop :=
  ∃ C p : ℕ, ∀ (n : ℕ) (A : List ℤ), 1 ≤ n → A.length = n →
    let Λ := C * (Nat.log 2 (n + 2) + 1) ^ p
    let tape := tapes (numBits a c n)
    numBits a c n ≤ Λ ∧
    (∀ bits : List Bool, (S.start bits A).cost ≤ Λ * n ∧
      ∀ π : Policy, π.Valid n → ∀ s : ℕ,
        Below (Λ * (n : ℝ) ^ (4 / 9 : ℝ)) (S.play bits A π s) ∧ Below (C * (n : ℝ) ^ (17 / 36 : ℝ)) (S.play bits A π s) ∧ stores bits A π s (Λ * n)) ∧
    (∀ π : Policy, π.Valid n → 1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1) ≤ prob tape fun bits => ∀ s ≤ n ^ a, Exact A π s (S.play bits A π s)) ∧
    ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ π : Γ → Policy, (∀ g ∈ coins, (π g).Valid n) →
      1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1) ≤ prob (coins ×ˢ tape) fun z => ∀ s ≤ n ^ a, Exact A (π z.1) s (S.play z.2 A (π z.1) s)

/-- **The memory** after `s` requests on the tape `bits`, for the file with the index of `O`: `Remembers` describes all that is stored, by equations, and
bounds its size by `M`, now and (`During`) at every moment of the next request. -/
def Stores (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) (π : Policy) (s M : ℕ) : Prop :=
  let S := service (index O K e a c)
  let r := S.reach π s (S.start bits A).val []
  ∃ g, Remembers O K e a c bits A r.1 r.2 (buildS A).val (startF O K e a c bits A.length (buildS A).val.own) g M

/-! ### The proof -/

private theorem Below.of_within {U : ℕ} {V : ℝ} {L : List Event} (h : Within U U L) (hU : (U : ℝ) ≤ V) : Below V L := by
  refine ⟨fun i => (Nat.cast_le.2 (h.1 i)).trans ?_, fun x hx => (Nat.cast_le.2 (h.2 x hx)).trans hU⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)

/-- For every service made of parts that keep their contracts. -/
theorem BelowHalf_parts {a c : ℕ} (P : Parts a c) : BelowHalfFor a c P.service (Stores P.epoch P.lim (P.e + 3) a c) := by
  refine ⟨16 * P.C * (4 + 72 * P.p) ^ P.p, P.p, ?_⟩
  rintro n A hn rfl Λ tape
  have q1 : 1 ≤ (4 + 72 * P.p) ^ P.p := Nat.one_le_pow _ _ (by omega)
  have c1 : 16 * P.C ≤ 16 * P.C * (4 + 72 * P.p) ^ P.p := Nat.le_mul_of_pos_right _ q1
  have l1 : 16 * (P.C * PivotAlg.lg A.length ^ P.p) ≤ Λ := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ c1
  have R := resources P A hn
  refine ⟨?_, fun bits => ⟨(R bits).1.trans (Nat.mul_le_mul_right _ (by omega)), fun π hπ s => ?_⟩, fun π hπ => Odds.policy_grid _ A (right P A hn) hπ,
    fun Γ coins ne π hπ => Odds.coins_grid _ A (right P A hn) ne π hπ⟩
  · refine (numBits_le a c _).trans (le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by have := Account.two_le_lg A.length; omega) ?_)) ((Nat.le_mul_of_pos_left _ (by norm_num)).trans l1))
    · unfold Parts.C Account.bigC; omega
    · unfold Parts.p; omega
  · obtain ⟨w, g, h⟩ := (R bits).2 π hπ s
    have b : P.C * PivotAlg.lg A.length ^ P.p * A.length ≤ Λ * A.length := Nat.mul_le_mul_right _ (by omega)
    refine ⟨.of_within w ?_, .of_within w ?_, g, { h with size := h.size.trans b, during := h.during.mono b }⟩
    · have t := (Scale.T_real (n := A.length) hn).2
      have l2 : (16 : ℝ) * ((P.C * PivotAlg.lg A.length ^ P.p : ℕ) : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast l1
      have x0 : (0 : ℝ) ≤ (A.length : ℝ) ^ (4 / 9 : ℝ) := by positivity
      rw [Nat.cast_mul]
      calc _ ≤ ((P.C * PivotAlg.lg A.length ^ P.p : ℕ) : ℝ) * (16 * (A.length : ℝ) ^ (4 / 9 : ℝ)) := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)
        _ = 16 * ((P.C * PivotAlg.lg A.length ^ P.p : ℕ) : ℝ) * (A.length : ℝ) ^ (4 / 9 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right l2 x0
    · have r := Scale.rate (n := A.length) hn P.C P.p
      push_cast at r ⊢; exact r

/-- **Exact range LIS with both operations below `√n`**: one explicit program for each `a`, `c`, for all `n`. -/
theorem BelowHalf (a c : ℕ) : ∃ K e : ℕ, BelowHalfFor a c (rangeLisS K e a c) (Stores epochS K e a c) := by
  obtain ⟨P, h1, h2⟩ := exists_parts a c
  exact ⟨P.lim, P.e + 3, h2 ▸ h1 ▸ BelowHalf_parts P⟩

end RangeLIS.Headline
