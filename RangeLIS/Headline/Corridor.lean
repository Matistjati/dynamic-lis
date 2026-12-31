module

public import RangeLIS.Corridor.Good
public import RangeLIS.Corridor.WrapRate

/-!
# DR, final theorem: deterministic exact range LIS, `n^{1/2 + o(1)}` steps per operation

**Without hypotheses.** The structure for one snapshot is `RangeLIS.Corridor.corridor` (`RangeLIS/Corridor/AlgDefs*.lean`); that it is exact and
costs `(n + 1) Φ` to make and `(1 + e) Φ` for a query with `e` changed cells is `RangeLIS.Corridor.corridor_good` (`RangeLIS/Corridor/Good.lean`).

**The problem.** An array of `n` cells, numbered from 0, each an integer or empty; assignments `A[x] := v` (`v = none` empties a cell;
no effect for `x ≥ n`) and queries `LIS(A[l..r])`, the length of a longest strictly increasing subsequence of the cells `l, …, r`, both
included (`rangeLis` in `RangeLIS/Spec.lean`, by brute force; `0` for `l > r`), in any order. `opsApply a₀ ops` is the array after the
assignments `ops`. A query does not change the structure, so statements about the state after `ops`, for every `ops`, cover every order
of the operations.

**The structure** (`RangeLIS/Corridor/WrapDefs.lean`, the amortised
variant): the current array, `corridor` for a snapshot of it, and the list of the cells assigned since. A query gives `corridor` these cells
with their present contents. At every `E`-th assignment it is made again from the current array.

**What is proved,** for every initial array. Deterministic; every bound holds for every sequence of operations.
1. **Every period `E ≥ 1`**, with `Φ = 2^(153 ⌊√(L · lg L)⌋)`, `L = lg n = ⌊log₂(n + 2)⌋ + 1`, after any assignments `ops`:
   every query is exact for all `l`, `r` and takes at most `(1 + e) Φ` steps, where `e < E` is the number of different cells assigned
   since the last snapshot, that is, by the last `|ops| mod E` assignments (`Wrap.changed`); preprocessing takes at most `(n + 1) Φ`; all
   assignments together at most `|ops| (⌊n / E⌋ + 1) Φ`, so `(⌊n / E⌋ + 1) Φ` each, amortised from the start, for every length of the run;
   a single one at most `(n + 1) Φ`; memory `(n + E + 1) Φ`.
2. **`E = ⌊√n⌋ + 1`** (computed by the structure, and counted): for every `ε > 0` there is a constant `K` such that preprocessing takes at most
   `K (n + 1)^(1 + ε)` steps, **every query at most `K (n + 1)^(1/2 + ε)`, and assignments `K (n + 1)^(1/2 + ε)` each, amortised**; a single
   assignment, and the memory, at most `K (n + 1)^(1 + ε)`.
3. **The whole line**: for every `ε > 0` there is one `K` such that for every `0 ≤ a ≤ 1` the period `⌈(n + 1)^a⌉` gives queries in `K (n + 1)^(a + ε)` and
   assignments in `K (n + 1)^(1 − a + ε)`, amortised; the rest as in 2.

**By reading.** The steps are those of the shared cost model (`RangeLIS/CostModel.lean`); that they bound the time on a word RAM up to a constant
needs numbers of `O(1)` words (`COST_MODEL.md`). An array that was written to is not used again in its old state. Memory is
`Wrap.memory`: the steps spent on what is stored since the last snapshot was made, the array included; that a step makes at most a constant
number of cells, that a new snapshot shares nothing with the old one, which is freed, and that the cells made by a query are freed when it
ends, is by reading. It is the memory between two operations. In 1 and 3 the structure is given the number `E`; computing it is not
counted. The steps of `corridor` are those it returns: that its definitions do no uncharged work is checked by `Checks/Charges.lean`, with sorting
(`msort`), binary search (`bsearch`) and the static kernels (`sKernel`) by their own counts (`RangeLIS/Charges/Static.lean`).

**What the bound means.** `Φ` is `n^{o(1)}`, but huge for every `n` that occurs: `√n Φ < n` holds only from about `n = 2^2,000,000` on. The theorem is
about growth.

**Not in the theorem:** a worst-case bound for one assignment below `(n + 1) Φ` (that is `RangeLIS.Headline.CorridorWorst`); the smaller `e`, the
number of cells that *differ* from the snapshot (here a cell counts from its assignment on, also when it gets its old content back).
-/

@[expose] public section

namespace RangeLIS.Headline

open RangeLIS.Corridor

theorem Corridor :
    (∀ (a₀ : Arr) (n E Φ : ℕ), a₀.length = n → 1 ≤ E → Φ = 2 ^ (153 * Nat.sqrt (lg n * lg (lg n))) →
      (Wrap.build corridor (Wrap.fixed E) a₀).cost ≤ (n + 1) * Φ ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          (Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).cost ≤ (1 + Wrap.changed E n ops) * Φ) ∧
        Wrap.changed E n ops < E ∧
        Wrap.total corridor (Wrap.fixed E) a₀ ops ≤ ops.length * ((n / E + 1) * Φ) ∧
        (∀ x v, (Wrap.assign corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) x v).cost ≤ (n + 1) * Φ) ∧
        Wrap.memory corridor (Wrap.fixed E) a₀ ops ≤ (n + E + 1) * Φ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n →
      ((Wrap.build corridor Wrap.rootPer a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Wrap.query corridor (Wrap.run corridor Wrap.rootPer a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Wrap.query corridor (Wrap.run corridor Wrap.rootPer a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (Wrap.total corridor Wrap.rootPer a₀ ops : ℝ) ≤ ops.length * (K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (∀ x v, ((Wrap.assign corridor (Wrap.run corridor Wrap.rootPer a₀ ops) x v).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
        (Wrap.memory corridor Wrap.rootPer a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ (a₀ : Arr) (n E : ℕ), a₀.length = n → E = ⌈((n : ℝ) + 1) ^ a⌉₊ →
      ((Wrap.build corridor (Wrap.fixed E) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)) ∧
        (Wrap.total corridor (Wrap.fixed E) a₀ ops : ℝ) ≤ ops.length * (K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
        (∀ x v, ((Wrap.assign corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) x v).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
        (Wrap.memory corridor (Wrap.fixed E) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) := by
  have hS := corridor_good
  refine ⟨?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · rintro a₀ n E Φ hn hE rfl
    have h := Wrap.tradeoff hS a₀ hn hE (Wrap.fixed_val E n) (Wrap.fixed_cost E n)
    exact ⟨(h []).2.2.1, fun ops => ⟨(h ops).1, (h ops).2.1, (h ops).2.2.2⟩⟩
  · obtain ⟨K, h⟩ := Wrap.exponents hS hε
    refine ⟨K, fun a₀ n hn => ?_⟩
    have := h (1 / 2) (by norm_num) (by norm_num) Wrap.rootPer a₀ n _ hn (Wrap.rootPer_val n) (Wrap.rootPer_cost n)
      (Wrap.rootPer_between n).1 (Wrap.rootPer_between n).2
    rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
  · obtain ⟨K, h⟩ := Wrap.exponents hS hε
    refine ⟨K, fun a ha ha1 a₀ n E hn hE => ?_⟩
    subst hE
    exact h a ha ha1 _ a₀ n _ hn (Wrap.fixed_val _ n) (Wrap.fixed_cost _ n) (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le

end RangeLIS.Headline
