import RangeLIS.PaperText.YGapSpace
import RangeLIS.PaperText.SweepInside
import RangeLIS.PaperText.SweepCube

/-!
# `thm:space` with every single insertion and deletion

**Paper 1, cor:single for cor:indel (b)**, for `thm:space`: **`thm_space_single`**.  It is `thm_space_list` (`YGapSpaceList.lean`) with one bound for every operation.  The power of the logarithm is `53 = 46 + 7`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap

open RangeLIS.PaperText.XGap (Edit)
open DynLIS.CubeOuter DirectLIS
open RangeLIS.Headline (prob prob_mono cubePrep cubeMemory)

/-- Preprocessing: the layout, the new array, and the structure for it. -/
def Sweep.Whole.preS {γ : Type} {M R : ℕ} (E : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (n U : ℕ) (xs : List (Option ℤ)) : Steps (Sweep.SwSt × γ) := do
  tick
  let G ← Sweep.startW n xs
  let c ← Sweep.arrW G
  let W ← GapSpace.preE E ω U c
  return (G, W)

/-- **cor:single for `thm:space`**: as `thm_space_list`, for lists that never have more than `n` places, with insertions, deletions, assignments and operations that empty a place.  For `t ≤ n^a` operations of an adversary that sees the reports, with probability at least `1 - n^{-e}` over the random words:

* all reports are right (`lis` of the values of the list, brute force);
* preprocessing takes at most `K n log^53(n+U)` steps, with one step for every random bit;
* **every single operation**, insertions and deletions included, takes at most `K n^{1/3} log^53(n+U)` steps, with its report;
* **memory**, before the first and after every operation, and inside every operation after each of its assignments (`mem`): `cubeMemory` of the structure, with `sizeW n + 2` cells for the new array and with `extra` words, is at most `K n log^53(n+U)`; and `cubeMemory` counts all that `cubeSpace` stores (`Space.Recent`).
  Between the operations `extra` is what the tree stores (`Sweep.Whole.store`: all pages, counters and sweeps). Inside an operation it is the old tree, all steps of `editT`, which pay for all that it writes, and two entries for each assignment and two more. `as i` are the assignments of the operation `i`.

The structure below is the one of `Headline.CubeSpace` for `a + 1` and `e`. -/
theorem thm_space_single (a e : ℕ) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n →
    let T := side (Sweep.sizeW n + 1 + 3)
    let R := repetitions (Sweep.sizeW n + 1 + 3) (2 * (a + 1) + 8 + e)
    let w := Shared.width T (T ^ 2)
    let E := cubeSpace T (T ^ 2) R
    ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t ≤ n ^ a,
      1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
        let ω := DynLIS.Headline.ranks T (T ^ 2) words
        let pre := Sweep.Whole.preS E ω n U xs
        let B := GapSpace.stepB E ω
        let reports := (Sweep.Whole.runR U B pre.val adv t).val.2
        let c' := some (Gap.bot U) :: (Sweep.cellsOf pre.val.1).map fun o => some (Gap.fill U o)
        let pol := GapSpace.polOf (Gap.advB U (Sweep.Whole.advR pre.val.1 adv))
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        ((w * R + pre.cost : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 53 ∧
        (∀ i < t, (Sweep.Whole.ct U B pre.val adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 53) ∧
        let state := fun i => (Sweep.Whole.runR U B pre.val adv i).val.1
        let as := fun i => Gap.inner U ((Sweep.editT (state i).1 (Sweep.Whole.ed U B pre.val adv i)).val.2.map GapList.up)
        let mem := fun W (extra : ℕ) => ∃ s' ≤ t * Sweep.sizeW n, W = (Space.reached E pol ω s' (E.start (U + 1) ω c').val []).1 ∧
          ((cubeMemory E (U + 1) c' pol T words s' + (Sweep.sizeW n + 2) + extra : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 53 ∧ Space.Recent (cubeSlow T (T ^ 2) R) E pol ω (U + 1) c' s'
        (∀ i ≤ t, mem (state i).2 (Sweep.Whole.store (state i).1)) ∧
        ∀ i < t, ∀ k ≤ (as i).length, mem (Gap.seqS B ((as i).take k) (state i).2 0).val.1 (Sweep.Whole.store (state i).1 + (Sweep.editT (state i).1 (Sweep.Whole.ed U B pre.val adv i)).cost + (2 * (as i).length + 2)) := by
  have h := Headline.CubeSpace.1 (a + 1) e
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ, C = 2 ^ 671 * ((2 * (a + 1) + 8 + e : ℕ) : ℝ) ^ 2 ∧ 0 ≤ C := ⟨_, rfl, mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)⟩
  rw [← hC] at h
  have hK := Gap.constE_ge C 46
  have hK1 : 0 ≤ Gap.constE C 46 := by have := abs_nonneg C; linarith
  have hK0 : 0 ≤ 10 * Gap.constE C 46 := by linarith
  refine ⟨Sweep.Whole.constT (10 * Gap.constE C 46) 46, fun n U hn => ?_⟩
  intro T R w E
  have hN : 2 ≤ Sweep.sizeW n := by have := Sweep.le_sizeW n; omega
  have hB := (h (List.replicate (Sweep.sizeW n + 1) none) (Sweep.sizeW n + 1) List.length_replicate (by omega)).1
  have hB := (Gap.growth_bits hN 46 hB (y := 0) (mul_nonneg hC0 (Real.log_natCast_nonneg _))).1
  refine ⟨(Sweep.Whole.grow_bits hn 46 hK0 (y := 0) (hB.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (mul_nonneg hK0 (Real.log_natCast_nonneg _))).1, fun xs hx hU adv hadv t ht => ?_⟩
  obtain ⟨g0, g2⟩ := Sweep.startW_spec hx
  have gt := Sweep.startW_cost hx
  have ga := Sweep.arrW_cost g0
  set G0 := (Sweep.startW n xs).val with hG0
  have hl := g0.length_cells
  have hA := Sweep.Whole.start_small (U := U) g0 hU
  have ok := Gap.advB_ok (Sweep.Whole.advR_ok g0 hU hadv)
  have hl' : (some (Gap.bot U) :: (Sweep.cellsOf G0).map fun o => some (Gap.fill U o)).length = Sweep.sizeW n + 1 := by rw [List.length_cons, List.length_map, hl]
  have hs : t * Sweep.sizeW n ≤ (Sweep.sizeW n + 1) ^ (a + 1) := by
    rw [pow_succ]; exact Nat.mul_le_mul (ht.trans (Nat.pow_le_pow_left ((show n ≤ Sweep.sizeW n by have := Sweep.le_sizeW n; omega).trans (Nat.le_succ _)) a)) (Nat.le_succ _)
  have g := (h (some (Gap.bot U) :: (Sweep.cellsOf G0).map fun o => some (Gap.fill U o)) (Sweep.sizeW n + 1) hl' (by omega)).2 (U + 1) (GapSpace.polOf (Gap.advB U (Sweep.Whole.advR G0 adv))) (t * Sweep.sizeW n)
    (GapSpace.front_list_small fun v hv => hU v (Sweep.Whole.mem_cells g0 hv)) (fun r => GapSpace.polOf_small ok r) hs
  have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (2 : ℝ) ≤ Sweep.sizeW n := by exact_mod_cast hN
  have pr : 1 - 1 / (n : ℝ) ^ e ≤ 1 - 1 / ((Sweep.sizeW n + 1 : ℕ) : ℝ) ^ e := by
    have : (n : ℝ) ^ e ≤ ((Sweep.sizeW n + 1 : ℕ) : ℝ) ^ e := pow_le_pow_left₀ h1.le (by exact_mod_cast (show n ≤ Sweep.sizeW n by have := Sweep.le_sizeW n; omega).trans (Nat.le_succ _)) e
    have := one_div_le_one_div_of_le (pow_pos h1 e) this
    linarith
  refine pr.trans (g.trans (prob_mono fun words _ hw => ?_))
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := hw
  intro ω pre B reports c' pol
  have pv : pre.val = (G0, (E.start (U + 1) ω (some (Gap.bot U) :: (Sweep.cellsOf G0).map fun o => some (Gap.fill U o))).val) := by
    change (Sweep.Whole.preS E ω n U xs).val = _
    simp only [Sweep.Whole.preS, GapSpace.preE, val_bind, val_mapL, val_pure, ← hG0, g2]
  have pc : pre.cost ≤ (E.start (U + 1) ω (some (Gap.bot U) :: (Sweep.cellsOf G0).map fun o => some (Gap.fill U o))).cost + (2300 * RangeLIS.PivotAlg.lg n ^ 3 * (n + 1) + 20 * Sweep.sizeW n) := by
    change (Sweep.Whole.preS E ω n U xs).cost ≤ _
    simp only [Sweep.Whole.preS, GapSpace.preE, cost_bind, cost_tick, cost_mapL, val_mapL, cost_pure, ← hG0, g2, hl]; omega
  have hc' : c' = some (Gap.bot U) :: (Sweep.cellsOf G0).map fun o => some (Gap.fill U o) := by change _ :: (Sweep.cellsOf pre.val.1).map _ = _; rw [pv]
  have hpol : pol = GapSpace.polOf (Gap.advB U (Sweep.Whole.advR G0 adv)) := by change GapSpace.polOf (Gap.advB U (Sweep.Whole.advR pre.val.1 adv)) = _; rw [pv]
  have hrep : reports = (Sweep.Whole.runR U B pre.val adv t).val.2 := rfl
  rw [hrep, hpol, hc', pv]
  generalize hc1 : (some (Gap.bot U) :: (Sweep.cellsOf G0).map fun o => some (Gap.fill U o)) = c1 at *
  set W₀ := (E.start (U + 1) ω c1).val with hW
  -- the constants
  have b3 : 20 ≤ 10 * Gap.constE C 46 * Real.log (n + U) ^ 46 := by
    obtain ⟨-, -, k1, -⟩ := Gap.logs hn U
    have k2 := pow_le_pow_left₀ Gap.log_two_pos.le k1 46
    have k3 : 0 < Real.log 2 ^ 46 := pow_pos Gap.log_two_pos 46
    have k4 : 2 * (Real.log 2 ^ 46)⁻¹ ≤ Gap.constE C 46 := le_add_of_nonneg_right (mul_nonneg (abs_nonneg C) (pow_nonneg zero_le_two _))
    have k5 : 2 ≤ Gap.constE C 46 * Real.log (n + U) ^ 46 := by
      calc (2 : ℝ) = 2 * (Real.log 2 ^ 46)⁻¹ * Real.log 2 ^ 46 := by rw [mul_assoc, inv_mul_cancel₀ k3.ne', mul_one]
        _ ≤ _ := mul_le_mul k4 k2 k3.le hK1
    linarith
  have big : ∀ x : ℝ, x ≤ ((Sweep.sizeW n + 1 : ℕ) : ℝ) * (C * Real.log (((Sweep.sizeW n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ 46) →
      x ≤ 10 * Gap.constE C 46 * Sweep.sizeW n * Real.log (Sweep.sizeW n + U) ^ 46 := fun x hx => by
    have k1 := Gap.growth hN U 46 (K := C) (m := (Sweep.sizeW n : ℝ)) (m' := ((Sweep.sizeW n + 1 : ℕ) : ℝ)) (z := 0) (Nat.cast_nonneg _) (by push_cast; linarith) (by linarith) (hx.trans (le_of_eq (by ring)))
    have k2 : 0 ≤ Gap.constE C 46 * Sweep.sizeW n * Real.log (Sweep.sizeW n + U) ^ 46 := mul_nonneg (mul_nonneg hK1 (by linarith)) (pow_nonneg (Sweep.Whole.log_size hn U).1 _)
    linarith
  obtain ⟨b1, b2⟩ := GapSpace.bridge (E := E) (ω := ω) (W₀ := W₀) (av := Gap.advB U (Sweep.Whole.advR G0 adv)) (t * Sweep.sizeW n)
  refine ⟨Sweep.Whole.reports_list g0 hU hadv (GapSpace.right_of_fine ok ?_), ?_, ?_⟩
  · rw [← hl, GapSpace.front_list, hc1, hl]; exact f1
  · have p1 : w * R + pre.cost ≤ cubePrep E (U + 1) c1 T words + (2300 * RangeLIS.PivotAlg.lg n ^ 3 * (n + 1) + 20 * Sweep.sizeW n) := by
      change w * R + pre.cost ≤ w * R + (E.start (U + 1) ω c1).cost + _
      rw [Nat.add_assoc]; exact Nat.add_le_add_left pc _
    have p2 : ((w * R + pre.cost : ℕ) : ℝ) ≤ (cubePrep E (U + 1) c1 T words : ℝ) + (2300 * (RangeLIS.PivotAlg.lg n : ℝ) ^ 3 * (n + 1) + 20 * Sweep.sizeW n) := by exact_mod_cast p1
    refine p2.trans (Sweep.Whole.grow_prep hn U 46 hK0 (by linarith) ?_ (big _ f2))
    have : 0 ≤ (RangeLIS.PivotAlg.lg n : ℝ) ^ 3 * (n + 1) := by positivity
    linarith
  -- memory, for any number of assignments
  have mem : ∀ s' ≤ t * Sweep.sizeW n, ∀ extra ≤ 4 * Sweep.sizeW n + 760000 * RangeLIS.PivotAlg.lg n ^ 6 + 6, ∃ s'' ≤ t * Sweep.sizeW n, (Gap.runL B W₀ (Gap.advB U (Sweep.Whole.advR G0 adv)) s').val.1 = (Space.reached E (GapSpace.polOf (Gap.advB U (Sweep.Whole.advR G0 adv))) ω s'' W₀ []).1 ∧
      ((cubeMemory E (U + 1) c1 (GapSpace.polOf (Gap.advB U (Sweep.Whole.advR G0 adv))) T words s'' + (Sweep.sizeW n + 2) + extra : ℕ) : ℝ) ≤ Sweep.Whole.constT (10 * Gap.constE C 46) 46 * n * Real.log (n + U) ^ (46 + 7) ∧
      Space.Recent (cubeSlow T (T ^ 2) R) E (GapSpace.polOf (Gap.advB U (Sweep.Whole.advR G0 adv))) ω (U + 1) c1 s'' := fun s' hs' extra hx => by
    refine ⟨s', hs', ?_, ?_, (f4 s' hs').2⟩
    · have := GapSpace.bridge_state (E := E) (ω := ω) (W₀ := W₀) (av := Gap.advB U (Sweep.Whole.advR G0 adv)) s' 0
      rw [Nat.zero_add] at this
      exact this.symm
    · have q1 : (extra : ℝ) ≤ 4 * Sweep.sizeW n + 760000 * (RangeLIS.PivotAlg.lg n : ℝ) ^ 6 + 6 := by exact_mod_cast hx
      have q2 : 0 ≤ (RangeLIS.PivotAlg.lg n : ℝ) ^ 6 := by positivity
      have q3 := Sweep.Whole.grow_extra (y := ((Sweep.sizeW n + 2 : ℕ) : ℝ) + extra) hn U 46 hK0 (by linarith) (by push_cast; linarith) (big _ (f4 s' hs').1)
      refine le_trans (le_of_eq ?_) q3
      push_cast; ring
  refine ⟨?_, fun i hi => ?_, fun i hi k hk => ?_⟩
  · intro i hi
    set X₀ : ℝ := C * (((Sweep.sizeW n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((Sweep.sizeW n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ 46 with hX
    have k1 := Gap.growth_one hN U 46 (le_of_eq hX)
    have hX0 : 0 ≤ X₀ := by obtain ⟨x, x1, -⟩ := b2 0 (Nat.mul_pos (by omega) (by omega)); exact (Nat.cast_nonneg x).trans (f3 x x1)
    have hf := Nat.floor_le hX0
    have hj : ∀ j < t * Sweep.sizeW n, Gap.tm B W₀ (Gap.advB U (Sweep.Whole.advR G0 adv)) j ≤ ⌊X₀⌋₊ + 1 := fun j hj => by
      obtain ⟨x, x1, x2⟩ := b2 j hj
      exact x2.le.trans (Nat.succ_le_succ (Nat.le_floor (f3 x x1)))
    have o := Sweep.Whole.grow_ops hn U 46 hK0 (z := X₀ + 6) (by linarith) (by linarith)
    refine le_trans (Nat.cast_le.2 (Sweep.Whole.ct_le g0 hU hadv hj hi)) (le_trans ?_ o)
    push_cast
    have k2 : (⌊X₀⌋₊ : ℝ) + 1 + 5 ≤ X₀ + 6 := by linarith
    gcongr
  · obtain ⟨s', h1, h2⟩ := Sweep.Whole.runR_state (B := B) (T0 := W₀) g0 hU hadv hi
    have := Sweep.Whole.store_le (Sweep.Whole.runR_holds (U := U) (B := B) (T0 := W₀) (adv := adv) g0 i)
    rw [h2]; exact mem s' h1 _ (this.trans (Nat.add_le_add_right (Nat.le_add_right _ _) 6))
  · obtain ⟨s', h1, h2⟩ := Sweep.Whole.runR_inside (B := B) (T0 := W₀) g0 hU hadv hi hk
    rw [h2]; exact mem s' h1 _ ((Sweep.Whole.inside_le g0 i).trans (Nat.le_add_right _ _))

end RangeLIS.PaperText
