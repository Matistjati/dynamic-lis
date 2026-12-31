module

public import RangeLIS.LowerWhole.MasksRun
public import RangeLIS.LowerWhole.MasksRead

/-!
# Combining simulations of masked vectors

A single exceptional event for the ranks suffices for all rows and vectors in a tile.
Fixing the ranks fixes the scripts for the voters. They may share their coins across
scripts since we sum error probabilities.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

open Voting

namespace Masks

variable {n : ℕ}

theorem bundle_out (b : Block) (hn : b.A ≤ n) (u : Tables n) (T : TileAlg) :
    ∀ (vs : List Vector) (s : Trial n → T.State),
      (∀ v ∈ vs, ∀ i < b.C.toNat, ¬ Miss (hitLists b v n (i + 1)) u) →
      (∀ t, (T.runFrom (s t) (vs.map (masked (masks u t)))).1 =
        (vs.map (masked (masks u t))).map (fun v => observed b v b.C.toNat)) →
      ((bundle (masks u) T).runFrom (b, s) vs).1 = vs.map (fun v => b.answers v b.C.toNat)
  | [], _, _, _ => rfl
  | v :: vs, s, h, out => by
    let r := fun t => T.step (s t) (masked (masks u t) v)
    have h1 : ∀ t, (r t).1.1 = observed b (masked (masks u t) v) b.C.toNat ∧
        (T.runFrom (r t).1.2 (vs.map (masked (masks u t)))).1 =
          (vs.map (masked (masks u t))).map (fun v => observed b v b.C.toNat) :=
      fun t => List.cons_eq_cons.mp (out t)
    have ih := bundle_out b hn u T vs (fun t => (r t).1.2)
      (fun w hw => h w (List.mem_cons_of_mem _ hw)) (fun t => (h1 t).2)
    refine congrArg₂ List.cons ?_ ih
    change (List.range b.C.toNat).map
      (fun i => decide (∃ t, (r t).1.1.getD i false = true)) = b.answers v b.C.toNat
    refine List.map_congr_left (fun i hi => Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_eq]
    have hi := List.mem_range.mp hi
    rw [← or_eq b v hn u hi (h v List.mem_cons_self i hi)]
    exact exists_congr fun t => by rw [(h1 t).1]

/-- Every tile is charged once per mask, independently of the readout. -/
theorem bundle_cost {ι : Type} [Fintype ι] (m : ι → ℤ → Bool) (T : TileAlg)
    (b : Block) : ∀ (vs : List Vector) (s : ι → T.State),
      ((bundle m T).runFrom (b, s) vs).2 =
        ∑ t, (T.runFrom (s t) (vs.map (masked (m t)))).2
  | [], _ => by simp [TileAlg.runFrom]
  | v :: vs, s => by
    let r := fun t => T.step (s t) (masked (m t) v)
    change (∑ t, (r t).2) + ((bundle m T).runFrom (b, fun t => (r t).1.2) vs).2 = _
    rw [bundle_cost m T b vs, ← sum_add_distrib]
    rfl

variable (B : Block) (vs : List Vector)

/-- A miss somewhere in this tile. -/
def Missed (u : Tables n) : Prop :=
  ∃ v ∈ vs, ∃ i < B.C.toNat, Miss (hitLists B v n (i + 1)) u

theorem missed_le (hl : vs.length = n) :
    pr (Missed (n := n) B vs) ≤ (n : ℝ) * B.C.toNat * (35 / 36) ^ copiesHalf n := by
  classical
  let p := (35 / 36 : ℝ) ^ copiesHalf n
  let bad := fun v (u : Tables n) => ∃ i ∈ range B.C.toNat, Miss (hitLists B v n (i + 1)) u
  have one : ∀ v ∈ vs.toFinset, pr (bad v) ≤ (B.C.toNat : ℝ) * p := by
    intro v _
    simpa only [card_range] using Counting.union_le (range B.C.toNat)
      (fun i => Miss (hitLists B v n (i + 1))) (fun i _ => miss_pr _)
  have he : Missed (n := n) B vs = fun u => ∃ v ∈ vs.toFinset, bad v u := by
    funext u; simp [Missed, bad]
  rw [he, mul_assoc]
  refine (Counting.union_le _ _ one).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Nat.cast_le.mpr (vs.toFinset_card_le.trans hl.le)

variable (kb : ℕ) (D : RWLStruct) {cP : ℕ} {KP cU a b : ℚ}

theorem trial_error (h : ℕ) (hl : vs.length = n) (hs : B.C * B.C ≤ B.B) (he : B.A = B.C)
    (hN : (lenProg.init B).length ≤ h) (ho : (lenProg.all B vs).length ≤ h)
    (hd : D.RCorrectUpTo (· % 2))
    (hc : D.RCostW cP KP (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ))
      (fun N => (cU : ℝ) * (N : ℝ) ^ (b : ℝ))) (hu : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pr (fun ω => output (team maskProg kb D n h (half n) cP KP cU a b ω) B vs ≠
      vs.map (fun v => observed B v B.C.toNat)) ≤
      (n : ℝ) * B.C.toNat * (35 / 36) ^ half n := by
  have nums := all_nums lenProg_good B he hs vs
  rw [hl] at nums
  exact Voting.error (P := maskProg) (arr := Block.state)
    (observe := fun b v => observed b v b.C.toNat)
    lenProg_good.init lenProg_good.final (fun b p v => mask_read b v p)
    kb D n h (half n) (KP := KP) hu ha hb B vs nums
    (on_of_global hd hc (lenProg_good.ne _) (lenProg_good.small _) hN ho
      (all_small lenProg_good B vs))

end Masks
end RangeLIS.Lower.Whole
