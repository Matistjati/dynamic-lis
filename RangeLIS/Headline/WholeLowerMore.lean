module

public import RangeLIS.LowerWhole.MasksMain
public import RangeLIS.LowerWhole.MasksScore
public import RangeLIS.LowerWhole.ThresholdInside
public import RangeLIS.LowerWhole.ThresholdHamming
public import RangeLIS.LowerWhole.TapesFair
public import RangeLIS.LowerWhole.TapesMain
public import RangeLIS.Headline.WholeLower

/-!
# Whole-array LIS with paid parity, a fixed threshold and unbounded fair bits

This extends `Headline/WholeLower.lean`. All results concern **declared costs**. The input
array and the entire stream are fixed before the coins are drawn. Correctness is marginal
for the structure and joint over all products for the resulting online OMv algorithm.
A rate `a` bounds cost by `O(N^a')` for every `a' > a`. This includes the paper's rates
by `rate_eta`. Rates are nonnegative. Arrays are nonempty with values in `1..2N`.

* `WholeLowerPaidParity` gives the tradeoff of Remark 11.4 of paper 1 with silent assignments.
  The masks of `MasksDefs` isolate a list containing a hit. See `Block.paid_score`
  for the bounds relating the number of hits to the gain. Masks share ranks across
  vectors and tiles. Distinct trials have independent ranks. The voters' coins are
  independent of all ranks. There is a separate state per mask and voter. See
  `mask_runs_inside` for legality and horizon bounds for all prefixes.
* `WholeLowerThreshold` gives Remark 11.3 of paper 1. A single threshold is supplied at the build.
  Only streams with the two allowed lengths, initially and after every assignment,
  require guarantees. See `ThresholdDefs`, `Block.threshold_promise` and
  `threshold_runs_inside`. This includes the scale `K = Θ(N^(3/5))`. The construction
  clears changed positions before installing their new values. `Block.family_sizes`
  gives the exact sizes of all three arrays at these exponents.
* The `Tapes` versions cover those two interfaces and automatic parity (Theorem 11.1 of paper 1).
  In `TapesDefs` an online machine gets one fresh independent fair bit per declared tick,
  without a horizon input or a bound on the number of bits. See `TapesLimits` for the limit
  interpretation. `TapesCut` converts it to a finite-seed structure with three copies.
  `W,d` specify the polynomial time limit of this conversion. `Tapes.Draw.auto_fair`,
  `paid_fair` and `fixed_fair` give explicit fair-bit seed coordinates for the resulting
  OMv algorithms, preserving correctness probabilities and declared costs. See also
  `Tapes.Draw.rank_charge` on sampling the masks. The separate `TapesMeasure` module
  identifies the prefix assumptions with the infinite product measure.

`Block.paper_count` in `ThresholdHamming` verifies the marker sweep that skips unchanged
candidates. `Block.same_sweep` identifies its reports with those of the automatic parity
reduction, which always pays for all `AB` real candidates.

Each `_reduction` is independent of the OMv conjecture. Its companion assumes hardness
for a class containing the displayed algorithms for the indicated parameter tuples. The connection
to the word RAM conjecture requires checking uniform implementations by reading,
including lazy bit access, interrupts and the bookkeeping charge `kb ≥ 1`. No machine
cost is certified by these statements. The test structures in `MasksWitness`,
`ThresholdWitness` and `TapesWitness` deliberately charge a full recomputation as one tick.
-/

@[expose] public section

namespace RangeLIS.Headline

open RangeLIS.Lower.Infer RangeLIS.Lower.Rand RangeLIS.Lower.Whole

/-- Paid parity, without any OMv assumption. -/
theorem WholeLowerPaidParity_reduction (kb : ℕ) (D : RWLStruct)
    (hD : D.RCorrectUpTo (· % 2)) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rmasksAlg kb x y H D cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rmasksAlg kb x y H D cP' KP' cU' a' b') :=
  masks_reduction kb D hD cP KP a b U Q hcost hU hQ ha hb h5 hab

/-- The paid parity tradeoff of Remark 11.4 of paper 1 in the finite-seed, declared-cost model. -/
theorem WholeLowerPaidParity (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RWLStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rmasksAlg kb x y H D cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectUpTo (· % 2)) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 5 ≤ a ∨ 1 ≤ 2 * a + b := by
  by_contra h
  obtain ⟨h5, hab⟩ := not_or.mp h
  obtain ⟨x, y, H, cP', KP', cU', a', b', ht, hp, hu, ha', hb', hC, ε, hε, hF⟩ :=
    WholeLowerPaidParity_reduction kb D hD cP KP a b U Q hcost hU hQ ha hb
      (not_le.mp h5) (not_le.mp hab)
  exact hOMv ε hε _ (hclass x y H cP' KP' cU' a' b' ht hp hu ha' hb') ⟨hC, hF⟩

/-- One threshold and two possible lengths, without an OMv assumption. The exponents
satisfy `y = 2 * x`, giving the scale of `Block.threshold_scale`. -/
theorem WholeLowerThreshold_reduction (kb : ℕ) (D : RThreshold) (hD : D.RCorrect)
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.RCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' : ℚ),
      TileExps x y H ∧ y = 2 * x ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rthresholdAlg kb x y H D cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rthresholdAlg kb x y H D cP' KP' cU' a') :=
  threshold_reduction kb D hD cP KP a U hcost hU ha h5

/-- The fixed threshold variant of Remark 11.3 of paper 1, including intermediate writes. -/
theorem WholeLowerThreshold (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RThreshold)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → y = 2 * x →
      0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' → 𝒜' (rthresholdAlg kb x y H D cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrect) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.RCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a) :
    1 / 5 ≤ a := by
  by_contra h
  obtain ⟨x, y, H, p, q, r, a', ht, hy, hq, hr, ha', hC, ε, hε, hF⟩ :=
    WholeLowerThreshold_reduction kb D hD cP KP a U hcost hU ha (not_le.mp h)
  exact hOMv ε hε _ (hclass x y H p q r a' ht hy hq hr ha') ⟨hC, hF⟩

/-- Automatic parity with unbounded fair bits, without an OMv assumption. -/
theorem WholeLowerTapes_reduction (kb : ℕ) (D : Tapes.Machine) (hD : D.AutoCorrect)
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.AutoCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rparityAlg kb x y H (D.auto W d).toRW cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rparityAlg kb x y H (D.auto W d).toRW cP' KP' cU' a') := by
  obtain ⟨W, d, hc, he⟩ := Tapes.Machine.finite_auto hD hcost hU
  exact ⟨W, d, WholeLower_reduction kb (D.auto W d) hc _ _ a _ he
    (Tapes.rate_overhead hU ha) ha h5⟩

/-- The automatic parity lower bound for unbounded fair bits. -/
theorem WholeLowerTapes (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : Tapes.Machine)
    (hclass : ∀ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H →
      0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' → 𝒜' (rparityAlg kb x y H (D.auto W d).toRW cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.AutoCorrect) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.AutoCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a) :
    1 / 5 ≤ a := by
  by_contra h
  obtain ⟨W, d, x, y, H, p, q, r, a', ht, hq, hr, ha', hC, ε, hε, hF⟩ :=
    WholeLowerTapes_reduction kb D hD cP KP a U hcost hU ha (not_le.mp h)
  exact hOMv ε hε _ (hclass W d x y H p q r a' ht hq hr ha') ⟨hC, hF⟩

/-- Paid parity with unbounded fair bits, without an OMv assumption. -/
theorem WholeLowerPaidParityTapes_reduction (kb : ℕ) (D : Tapes.Machine)
    (hD : D.PaidCorrect) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.PaidCost cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (W d x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rmasksAlg kb x y H (D.paid W d) cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rmasksAlg kb x y H (D.paid W d) cP' KP' cU' a' b') := by
  obtain ⟨W, d, hc, he⟩ := Tapes.Machine.finite_paid hD hcost hU hQ
  exact ⟨W, d, WholeLowerPaidParity_reduction kb (D.paid W d) hc _ _ a b _ _ he
    (Tapes.rate_overhead hU ha) (Tapes.rate_overhead hQ hb) ha hb h5 hab⟩

/-- The paid parity tradeoff for unbounded fair bits. -/
theorem WholeLowerPaidParityTapes (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : Tapes.Machine)
    (hclass : ∀ (W d x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rmasksAlg kb x y H (D.paid W d) cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.PaidCorrect) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.PaidCost cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 5 ≤ a ∨ 1 ≤ 2 * a + b := by
  by_contra h
  obtain ⟨h5, hab⟩ := not_or.mp h
  obtain ⟨W, d, x, y, H, p, q, r, a', b', ht, hq, hr, ha', hb', hC, ε, hε, hF⟩ :=
    WholeLowerPaidParityTapes_reduction kb D hD cP KP a b U Q hcost hU hQ ha hb
      (not_le.mp h5) (not_le.mp hab)
  exact hOMv ε hε _ (hclass W d x y H p q r a' b' ht hq hr ha' hb') ⟨hC, hF⟩

/-- One fixed threshold with unbounded fair bits, without an OMv assumption. -/
theorem WholeLowerThresholdTapes_reduction (kb : ℕ) (D : Tapes.Machine) (hD : D.FixedCorrect)
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.FixedCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ),
      TileExps x y H ∧ y = 2 * x ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rthresholdAlg kb x y H (D.fixed W d) cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rthresholdAlg kb x y H (D.fixed W d) cP' KP' cU' a') := by
  obtain ⟨W, d, hc, he⟩ := Tapes.Machine.finite_fixed hD hcost hU
  exact ⟨W, d, WholeLowerThreshold_reduction kb (D.fixed W d) hc _ _ a _ he
    (Tapes.rate_overhead hU ha) ha h5⟩

/-- The promised threshold lower bound for unbounded fair bits. -/
theorem WholeLowerThresholdTapes (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : Tapes.Machine)
    (hclass : ∀ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → y = 2 * x →
      0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' → 𝒜' (rthresholdAlg kb x y H (D.fixed W d) cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.FixedCorrect) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.FixedCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a) :
    1 / 5 ≤ a := by
  by_contra h
  obtain ⟨W, d, x, y, H, p, q, r, a', ht, hy, hq, hr, ha', hC, ε, hε, hF⟩ :=
    WholeLowerThresholdTapes_reduction kb D hD cP KP a U hcost hU ha (not_le.mp h)
  exact hOMv ε hε _ (hclass W d x y H p q r a' ht hy hq hr ha') ⟨hC, hF⟩

end RangeLIS.Headline
