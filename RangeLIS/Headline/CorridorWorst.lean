module

public import RangeLIS.Corridor.Good
public import RangeLIS.Corridor.WorstRate

/-!
# DR, worst case: deterministic exact range LIS, `n^{1/2 + o(1)}` steps for every single operation

**Without hypotheses.** The variant of `RangeLIS.Headline.Corridor` in which no assignment is expensive. The structure for one snapshot is the same,
`RangeLIS.Corridor.corridor`, with `RangeLIS.Corridor.corridor_good` (`RangeLIS/Corridor/Good.lean`).

**The problem.** An array of `n` cells, numbered from 0, each an integer or empty; assignments `A[x] := v` (`v = none` empties a cell;
no effect for `x ≥ n`) and queries `LIS(A[l..r])`, the length of a longest strictly increasing subsequence of the cells `l, …, r`, both
included (`rangeLis` in `RangeLIS/Spec.lean`, by brute force; `0` for `l > r`), in any order. `opsApply a₀ ops` is the array after the
assignments `ops`. A query does not change the structure, so statements about the state after `ops`, for every `ops`, cover every order
of the operations.

**The structure** (`RangeLIS/Corridor/WorstDefs.lean`, last paragraph): the current
array, `corridor` for a snapshot of it, and the list of the cells assigned since. At every `E`-th assignment a new snapshot is ordered. The
structure for it is made during the next `E` assignments, each of which pays the same share, and then replaces the old one. The share is computed
by the structure in preprocessing, and counted.

**What is proved,** for every initial array. Deterministic; every bound is for a single operation in the worst case, after every sequence of
assignments.
1. **Every period `E ≥ 1`**, with `Φ = 2^(153 ⌊√(L · lg L)⌋)`, `L = lg n = ⌊log₂(n + 2)⌋ + 1`: every query is exact for all `l`, `r` and takes at
   most `(1 + e) Φ` steps, where `e < 2E` is the number of different cells assigned since the serving snapshot was ordered, one period before the
   last multiple of `E` (`Worst.changed`; before the first multiple of `E` it is the initial array); **every assignment takes at most `(⌊n / E⌋ + 1) Φ`**; preprocessing `(n + 1) Φ`;
   memory `(n + E + 1) Φ`.
2. **`E = ⌊√n⌋ + 1`** (computed by the structure, and counted): for every `ε > 0` there is a constant `K` such that **every query and every assignment
   takes at most `K (n + 1)^(1/2 + ε)` steps**; preprocessing and memory at most `K (n + 1)^(1 + ε)`.
3. **The whole line**: for every `ε > 0` there is one `K` such that for every `0 ≤ a ≤ 1` the period `⌈(n + 1)^a⌉` gives every query in
   `K (n + 1)^(a + ε)` and every assignment in `K (n + 1)^(1 − a + ε)`; preprocessing and memory as in 2.

**By reading.** (a) *New here:* `RangeLIS/Corridor/Later.lean`. The steps of making the next snapshot are paid in parts, and its value is not
available before all are paid. That a sequential program can be stopped and resumed like this needs that nobody else writes to what it reads or
has written. Here it is given two lists, which are never written to, and makes its arrays itself (`Worst.renew`).
(b) The old snapshot is dropped when the next one is adopted. In the cost model freeing memory costs nothing, here as everywhere. A real program frees
the old snapshot in parts during the next period: it has at most a constant number of cells for each step that made it.
(c) The steps are those of the shared cost model (`RangeLIS/CostModel.lean`); that they bound the time on a word RAM up to a constant needs
numbers of `O(1)` words (`COST_MODEL.md`). Arithmetic is free in the cost model for numbers of any size. `Worst.stored_small`
(`RangeLIS/Corridor/SizeMain.lean`) bounds all numbers in the state between two operations, where the job counts with its result: `2n + 2` in both
snapshots and in the lists of changed cells, `E` for the period and the age, `s/E + 2` for numbers of periods after `s` assignments, and
`(n + 1)(Φ + 2) + 2E + 5` (`Φ` with 149 in place of 153) for the share and the unpaid steps. Positions of assignments are stored as given, also outside the array;
values are only compared and copied. If the period, the positions and the number of assignments are at most `(n + 2)^c`, all have at most
`(153 + c) L + 2` bits (`stored_poly`, `SizeList.lean`). By reading only: what a job that is not finished stores; numbers that exist only during an
operation and have no lemma; lengths and pointers. An array that was written to is not used
again in its old state.
(d) Memory is `Worst.memory`: the steps of preprocessing and those paid since the serving snapshot was ordered. Everything stored was made in one of
these, and a step makes at most a constant number of cells. It is the memory between two operations.
(e) In 1 and 3 the structure is given the number `E`; computing it is not counted.
(f) The steps of `corridor` are those it returns: that its definitions, and those of this structure, do no uncharged work is checked by
`Checks/Charges.lean`, with sorting (`msort`), binary search (`bsearch`) and the static kernels (`sKernel`) by their own counts
(`RangeLIS/Charges/Static.lean`). It also refuses every definition that looks into a `Later`.

**What the bound means.** `Φ` is `n^{o(1)}`, but huge for every `n` that occurs: `√n Φ < n` holds only from about `n = 2^2,000,000` on. The share is computed from the proved bound for the steps of
`corridor`, not from its real steps, so for such `n` the first assignment of a period pays for the whole job. The theorem is about growth.

**Not in the theorem:** the smaller `e`, the number of cells that *differ* from the snapshot (here a cell counts from its assignment on, also when it
gets its old content back).
-/

@[expose] public section

namespace RangeLIS.Headline

open RangeLIS.Corridor

theorem CorridorWorst :
    (∀ (a₀ : Arr) (n E Φ : ℕ), a₀.length = n → 1 ≤ E → Φ = 2 ^ (153 * Nat.sqrt (lg n * lg (lg n))) →
      (Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost ≤ (n + 1) * Φ ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          (Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).cost ≤ (1 + Worst.changed E n ops) * Φ) ∧
        Worst.changed E n ops < 2 * E ∧
        (∀ x v, (Worst.assign corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) x v).cost ≤ (n / E + 1) * Φ) ∧
        Worst.memory corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops ≤ (n + E + 1) * Φ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n →
      ((Worst.build corridor Wrap.rootPer (Worst.phiS 149) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Worst.query corridor (Worst.run corridor Wrap.rootPer (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Worst.query corridor (Worst.run corridor Wrap.rootPer (Worst.phiS 149) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (∀ x v, ((Worst.assign corridor (Worst.run corridor Wrap.rootPer (Worst.phiS 149) a₀ ops) x v).cost : ℝ) ≤
          K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (Worst.memory corridor Wrap.rootPer (Worst.phiS 149) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ (a₀ : Arr) (n E : ℕ), a₀.length = n → E = ⌈((n : ℝ) + 1) ^ a⌉₊ →
      ((Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)) ∧
        (∀ x v, ((Worst.assign corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) x v).cost : ℝ) ≤
          K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
        (Worst.memory corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) := by
  have hS := corridor_good
  have hc : 2 ≤ 149 := by norm_num
  refine ⟨?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · rintro a₀ n E Φ hn hE rfl
    have h := Worst.tradeoff hS hc a₀ hn hE (Wrap.fixed_val E n) (Wrap.fixed_cost E n)
    exact ⟨(h []).2.2.1, fun ops => ⟨(h ops).1, (h ops).2.1, (h ops).2.2.2⟩⟩
  · obtain ⟨K, h⟩ := Worst.exponents hS hc hε
    refine ⟨K, fun a₀ n hn => ?_⟩
    have := h (1 / 2) (by norm_num) (by norm_num) Wrap.rootPer a₀ n _ hn (Wrap.rootPer_val n) (Wrap.rootPer_cost n)
      (Wrap.rootPer_between n).1 (Wrap.rootPer_between n).2
    rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
  · obtain ⟨K, h⟩ := Worst.exponents hS hc hε
    refine ⟨K, fun a ha ha1 a₀ n E hn hE => ?_⟩
    subst hE
    exact h a ha ha1 _ a₀ n _ hn (Wrap.fixed_val _ n) (Wrap.fixed_cost _ n) (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le

end RangeLIS.Headline
