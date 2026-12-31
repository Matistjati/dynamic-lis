module

public import RangeLIS.LowerWhole.ThresholdDecode
public import RangeLIS.LowerWhole.MasksCorrect

/-!
# Reduction for one fixed threshold

Use tile exponents `x = 1` and `y = 2`. Thus the array and threshold have the scales of
`Block.threshold_scale`. Round the bounds up before applying the existing budgets.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Threshold

open Voting

def Scripts (D : RThreshold) (cP : ℕ) (KP cU a : ℚ) : Prop :=
  ∀ (h : ℕ) (b : Block) (vs : List Vector), (thresholdProg.init b).length ≤ h →
    (thresholdProg.all b vs).length ≤ h →
    On D.decode.toRW h thresholdProg.mod (thresholdProg.init b) (thresholdProg.all b vs) cP KP
      (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ)) (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ))

theorem budget {D : RThreshold} {cP KP a : ℝ} {a' : ℚ} {U : ℕ → ℝ}
    (hd : D.RCorrect) (hc : D.RCost cP KP U) (hu : Rate U a) (ha : a < a') (h1 : a < 1) :
    ∃ (p : ℕ) (q r : ℚ), 0 ≤ q ∧ 0 ≤ r ∧ Scripts D p q r a' := by
  obtain ⟨c, h⟩ := hu 1 h1
  obtain ⟨d, h'⟩ := hu a' ha
  obtain ⟨q, hq⟩ := exists_rat_gt (|KP| + |c|)
  obtain ⟨r, hr⟩ := exists_rat_gt (max d 0)
  have hq0 : (0 : ℝ) ≤ q := (by positivity : 0 ≤ |KP| + |c|).trans hq.le
  have hr0 : (0 : ℝ) ≤ r := (le_max_right d _).trans hr.le
  refine ⟨⌈max cP 1⌉₊, q, r, by exact_mod_cast hq0, by exact_mod_cast hr0, ?_⟩
  intro t b vs hl ho
  have on := RThreshold.on_script hd hc h b vs hl ho
  let N := (thresholdProg.init b).length
  have hn : 1 ≤ N := List.length_pos_iff.mpr (thresholdProg_good.ne b)
  have he : (|KP| + |c|) * (N : ℝ) ^ max cP 1 ≤
      (q : ℝ) * (N : ℝ) ^ ((⌈max cP 1⌉₊ : ℕ) : ℝ) :=
    mul_le_mul hq.le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil _))
      (by positivity) hq0
  have hu' : U N ≤ (r : ℝ) * (N : ℝ) ^ (a' : ℝ) := (h' N hn).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hr.le) (by positivity))
  exact ⟨on.build.trans he, on.total.trans (add_le_add (add_le_add he
    (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left (mul_nonneg hr0 (by positivity)) (Nat.cast_nonneg _))), on.correct⟩

theorem correct {x y H p : ℕ} {q r a : ℚ} (kb : ℕ) (D : RThreshold) (ht : TileExps x y H)
    (hon : Scripts D p q r a) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    ROMvCorrect (rthresholdAlg kb x y H D p q r a) := by
  intro n M vs hn hvs
  let z := sizes x y H n
  let h := horizonW thresholdProg z n
  let T := team thresholdProg kb D.decode.toRW n h (copiesHalf n) p q r a a
  refine square kb (sizes x y H) T n M vs hn
    (2 * (n : ℝ) ^ 2 * (35 / 36) ^ copiesHalf n) (by positivity) ?_ ?_
  · linarith [copies_err n]
  intro i j B V
  have hl : V.length = n := by rw [List.length_map, hvs]
  obtain ⟨hs, hc, -⟩ := sizes_ok ht hn
  have hC : B.C.toNat = z.c := Int.toNat_natCast _
  have hB : B.B.toNat = z.b := Int.toNat_natCast _
  obtain ⟨hN, ho, nums⟩ := inside thresholdProg_good z n M i j V hs hl
  have he := error (observe := fun b v => b.answers v b.C.toNat)
    thresholdProg_good.init thresholdProg_good.final thresholdProg_good.bits
    kb D.decode.toRW n h (copiesHalf n) hr ha ha B V (by rw [hC, hB]; exact nums)
    (hon h B V hN ho)
  have hR : thresholdProg.nR B.C.toNat B.B.toNat ≤ 2 * n := by
    rw [hC, hB]
    change z.c * (z.b + z.c * z.c) ≤ _
    have hs' : z.c * z.c ≤ z.b := hs
    have hc' : z.c * z.b ≤ n := hc
    exact (Nat.mul_le_mul_left z.c (Nat.add_le_add_left hs' z.b)).trans (by linarith)
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hR)
    (Nat.cast_nonneg (α := ℝ) n)
  push_cast at this
  linarith

theorem shape {p a : ℝ} (ha : 0 ≤ a) (h5 : a < 1 / 5) :
    ∃ H : ℕ, Shape 1 2 H p a a ((1 + 2 : ℕ) : ℝ) (1 - 5 * a) := by
  obtain ⟨H, hH⟩ := exists_nat_ge (max p 2 * 5)
  refine ⟨H, ha, ha, by norm_num, by norm_num, by linarith, by linarith, le_rfl,
    by norm_num, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

end Threshold

theorem threshold_reduction (kb : ℕ) (D : RThreshold) (hD : D.RCorrect)
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.RCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' : ℚ),
      TileExps x y H ∧ y = 2 * x ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rthresholdAlg kb x y H D cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rthresholdAlg kb x y H D cP' KP' cU' a') := by
  obtain ⟨a', haa, h5'⟩ := exists_rat_btwn h5
  obtain ⟨p, q, r, hq, hr, h⟩ := Threshold.budget hD hcost hU haa (by linarith)
  have ha' : (0 : ℝ) ≤ a' := ha.trans haa.le
  have qa : 0 ≤ a' := by exact_mod_cast ha'
  obtain ⟨H, s⟩ := Threshold.shape (p := (p : ℝ)) ha' h5'
  exact ⟨1, 2, H, p, q, r, a', s.exps, rfl, hq, hr, qa,
    Threshold.correct kb D s.exps h hr qa,
    prog_rfast thresholdProg_good kb D.decode.toRW s (by norm_num)
      (thresholdProg_within s.hy) hq hr qa qa⟩

end RangeLIS.Lower.Whole
