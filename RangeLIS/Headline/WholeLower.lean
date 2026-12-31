module

public import RangeLIS.LowerWhole.Auto

/-!
# Whole-array lower bound, final theorems: under OMv, dynamic LIS needs `N^(1/5 − o(1))` amortised

Paper: Section 11 of paper 1. The structure is asked only
for the **whole** array; there are no subarray queries.

**The problem.** An array of `N` integers. An operation assigns `A[p] := y`; after it the structure
reports the length of a longest strictly increasing subsequence of the whole array (`lis` in
`RangeLIS/Spec.lean`, defined by brute force).
**OMv:** preprocess a Boolean `n × n` matrix `M`; then, for `n` vectors `v` given one at a time,
output `Mv` before the next.

**What is proved.** All times are **declared steps**: a structure and an algorithm say what each of
their operations costs, and there is no machine model. "Rate `a`" (`Rate`) means at most
`N^(a + o(1))` up to a constant factor; it is an upper bound for the exponent. Always `a, b ≥ 0`.
* `WholeLower_reduction`, no hypothesis about OMv. Let `D` report after every assignment, with each
  report right **modulo 2** with probability at least `2/3`, and let preprocessing and `t`
  assignments cost at most `KP·N^cP + t·U(N)` declared steps in expectation, `U` of rate `a < 1/5`,
  on every sequence fixed before the coins are drawn. Then the explicit algorithm
  `rparityAlg … D.toRW …` solves OMv: on every fixed input all products are right with probability
  at least `2/3`, and it takes at most `K·n^(3−ε)` declared steps on every seed, for some `ε > 0`.
* `WholeLower`: hence `a ≥ 1/5` under the OMv conjecture for randomised algorithms: no uniform
  exponent below `1/5` is possible; `1/5` itself is not excluded. This is Theorem 11.1 of paper 1 in the model of
  declared costs, with `U(N) = c·N^(a + η(N))`, `η → 0`, for structures that get a bound `h` for the
  length of the array and of the sequence and one uniform seed from a finite set, which may depend
  on `h`. An exact length gives its parity, so structures for exact lengths are covered.
* `WholeLowerDet_reduction`, `WholeLowerDet`: the same for deterministic structures and the
  conjecture for deterministic algorithms.
* `WholeLowerPaid`, `WholeLowerPaidRand`: assignments are silent and have rate `a`, a report is a
  separate operation of rate `b`, and reports are **exact lengths**: `a ≥ 1/5` or `2a + b ≥ 1`. With
  `WholeLowerPaid_reduction`, `WholeLowerPaidRand_reduction`.
The reductions also give `TileExps x y H` for the exponents of the tile sizes: `1 ≤ x`, `2x ≤ y`,
`x + y ≤ H`. Then no run leaves the hypotheses about the structure or the bound `h` it is given
(`runs_inside` in `LowerWhole/RGood.lean`).

**The hypotheses about the structure** are only about non-empty arrays with values in `{1, …, 2N}`
and assignments inside the array with such values. By reading, also a structure that takes only
values below the length of its array is covered: add ones at the end up to the length `4N`. No value
is below 1, so they do not change the length of a longest strictly increasing subsequence.

**Assumed** (not in the reductions): `OMvConj 𝒜'` or `ROMvConj 𝒜'` for a class `𝒜'` of algorithms:
no algorithm of `𝒜'` is correct in `O(n^(3−ε))` declared steps, `ε > 0`; and that `𝒜'` contains the
constructed algorithms for all parameters with `TileExps` and nonnegative budgets (`hclass`). The
conjecture of Henzinger, Krinninger, Nanongkai and Saranurak (2015) implies the first for every
class of algorithms that a uniform word RAM can run within a constant factor of their declared
steps. For the class of all algorithms it is false (`not_conj_all`, `not_rconj_all`), and the
theorems then say nothing.

**By reading:**
* **The step to the word RAM conjecture** requires `kb ≥ 1`. For each parameter tuple we need
  one uniform word RAM that runs the construction within a constant factor of its declared steps.
  This requires an implementation of `D` within those costs, including sampling the seed and
  interrupting a copy inside an operation in the randomised case. The RAM uses stored tables
  where the Lean code recomputes. See `LowerWhole/Defs.lean` (1 to 4) and
  `LowerWhole/RDefs.lean` (5 to 7).
* `kb` is the charge for one unit of the reduction's own work. Every `kb ≥ 1` covers the listed work
  up to a constant factor. With `kb = 0` it is free, also input and output, so a class with honest
  costs need not contain the algorithm, and the theorem need not say anything about it.
* A structure that draws random bits as it runs, without a bound on their number, is not covered
  literally.

**Differences from the paper:** all tiles use the same seed (the union bound needs no independence
between tiles); every copy has its own limit for the build and for the run, where the paper has
one limit for everything; and the candidates for all columns of a tile are written again for each
vector.
`WholeLower` uses the paper's array with a marker. `WholeLowerPaid` uses the array without one of Remark 11.4 of paper 1, and compares lengths with a threshold.
**Not in the theorems:** the tradeoff for reports of the parity (Remark 11.4 of paper 1 isolates hits with random
masks for that); the threshold version (Remark 11.3 of paper 1); adversaries that see the answers;
insertions and deletions.

**To check the statements, read** `LowerWhole/Defs.lean`, `LowerWhole/RDefs.lean`, the definitions
in `LowerWhole/Auto.lean`, in `LowerWhole/Marker.lean` (`changes`, `setVec`, `setRow`, `setLine`)
and at the top of `LowerWhole/Parity.lean`, and the block and its array in `LowerWhole/Band/`. That
the hypotheses about the structure can hold, also with wrong answers, and that the constructions
give the right products on small matrices: `Tests/LowerVacuity.lean`, `Tests/LowerVacuityRandom.lean`, `Tests/LowerVacuityParity.lean`. Some examples declare one step for a full recomputation. The structure `scan`
charges `N²` per report. The tests check declared costs only.
-/

@[expose] public section

namespace RangeLIS.Headline

open RangeLIS.Lower.Infer RangeLIS.Lower.Rand RangeLIS.Lower.Whole

/-! ### A report after every assignment, right modulo 2 -/

theorem WholeLower_reduction (kb : ℕ) (D : RAutoStruct) (hD : D.RCorrectUpTo (· % 2))
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.RCostA cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rparityAlg kb x y H D.toRW cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rparityAlg kb x y H D.toRW cP' KP' cU' a') := by
  obtain ⟨c, hc⟩ := hU 1 (by linarith)
  exact rparity_reduction kb D.toRW (RAutoStruct.toRW_correct hD) _ _ a U _
    (RAutoStruct.toRW_cost hcost hc) hU rate_zero ha h5

theorem WholeLower (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RAutoStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' →
      𝒜' (rparityAlg kb x y H D.toRW cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectUpTo (· % 2)) (cP KP c a : ℝ) (η : ℕ → ℝ)
    (hη : Filter.Tendsto η Filter.atTop (nhds 0))
    (hcost : D.RCostA cP KP (fun N => c * (N : ℝ) ^ (a + η N))) (ha : 0 ≤ a) : 1 / 5 ≤ a := by
  by_contra h
  obtain ⟨x, y, H, cP', KP', cU', a', h0, h1, h2, h3, hC, ε, hε, hF⟩ :=
    WholeLower_reduction kb D hD cP KP a _ hcost (rate_eta c a hη) ha (not_le.mp h)
  exact hOMv ε hε _ (hclass x y H cP' KP' cU' a' h0 h1 h2 h3) ⟨hC, hF⟩

theorem WholeLowerDet_reduction (kb : ℕ) (D : AutoStruct) (hD : D.CorrectUpTo (· % 2))
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.CostA cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (parityAlg kb x y H D.toW) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (parityAlg kb x y H D.toW) := by
  obtain ⟨c, hc⟩ := hU 1 (by linarith)
  exact parity_reduction kb D.toW (AutoStruct.toW_correct hD) _ _ a U _
    (AutoStruct.toW_cost hcost hc) hU rate_zero ha h5

theorem WholeLowerDet (𝒜' : OMvAlg → Prop) (kb : ℕ) (D : AutoStruct)
    (hclass : ∀ x y H : ℕ, TileExps x y H → 𝒜' (parityAlg kb x y H D.toW))
    (hOMv : OMvConj 𝒜')
    (hD : D.CorrectUpTo (· % 2)) (cP KP c a : ℝ) (η : ℕ → ℝ)
    (hη : Filter.Tendsto η Filter.atTop (nhds 0))
    (hcost : D.CostA cP KP (fun N => c * (N : ℝ) ^ (a + η N))) (ha : 0 ≤ a) : 1 / 5 ≤ a := by
  by_contra h
  obtain ⟨x, y, H, h0, hC, ε, hε, hF⟩ :=
    WholeLowerDet_reduction kb D hD cP KP a _ hcost (rate_eta c a hη) ha (not_le.mp h)
  exact hOMv ε hε _ (hclass x y H h0) ⟨hC, hF⟩

/-! ### Silent assignments and paid reports of the exact length -/

theorem WholeLowerPaid_reduction (kb : ℕ) (D : WLStruct) (hD : D.CorrectW) (cP KP a b : ℝ)
    (U Q : ℕ → ℝ) (hcost : D.CostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (wholeAlg kb x y H D) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (wholeAlg kb x y H D) :=
  whole_reduction kb D hD cP KP a b U Q hcost hU hQ ha hb h5 hab

theorem WholeLowerPaid (𝒜' : OMvAlg → Prop) (kb : ℕ) (D : WLStruct)
    (hclass : ∀ x y H : ℕ, TileExps x y H → 𝒜' (wholeAlg kb x y H D)) (hOMv : OMvConj 𝒜')
    (hD : D.CorrectW) (cP KP a b : ℝ) (U Q : ℕ → ℝ) (hcost : D.CostW cP KP U Q)
    (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 / 5 ≤ a ∨ 1 ≤ 2 * a + b :=
  whole_tradeoff 𝒜' kb D hclass hOMv hD cP KP a b U Q hcost hU hQ ha hb

theorem WholeLowerPaidRand_reduction (kb : ℕ) (D : RWLStruct) (hD : D.RCorrectW) (cP KP a b : ℝ)
    (U Q : ℕ → ℝ) (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rwholeAlg kb x y H D cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rwholeAlg kb x y H D cP' KP' cU' a' b') :=
  rwhole_reduction kb D hD cP KP a b U Q hcost hU hQ ha hb h5 hab

theorem WholeLowerPaidRand (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RWLStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rwholeAlg kb x y H D cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectW) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 5 ≤ a ∨ 1 ≤ 2 * a + b :=
  rwhole_tradeoff 𝒜' kb D hclass hOMv hD cP KP a b U Q hcost hU hQ ha hb

end RangeLIS.Headline
