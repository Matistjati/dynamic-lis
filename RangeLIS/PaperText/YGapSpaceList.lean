import RangeLIS.PaperText.YGapSpace
import RangeLIS.PaperText.YGapListSize

/-!
# `thm:space` with insertions, deletions and empty places

As `thm_cube_list` (`YGapList.lean`), for the structure of `Headline.CubeSpace` and with its bound for the memory. The power of the logarithm is `48 = 46 + 2`.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit Holds cellsOf credit startG cellsG)
open DynLIS.CubeOuter DirectLIS
open RangeLIS.Headline (prob prob_mono cubePrep cubeMemory)

/-- Preprocessing: the layout, the new array, and the structure for it. -/
def Cube.GapSpace.preL {γ : Type} {M R : ℕ} (E : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (n U : ℕ) (xs : List (Option ℤ)) : Steps (GapSt × γ) := do
  tick
  let G ← startG n xs
  let c ← cellsG G
  let W ← GapSpace.preE E ω U c
  return (G, W)

/-- **`thm:space` for lists**, with insertions, deletions, assignments and operations that empty a place. The list never has more than `n` places, and some may be empty, at the start too. For `t ≤ n^a` operations of an adversary that sees the reports, with probability at least `1 - n^{-e}` over the random words:

* all reports are right (`lis` of the values of the list, brute force);
* preprocessing takes at most `K n log^48(n+U)` steps, with one step for every random bit;
* **every single** operation that assigns to a place or empties it takes at most `K n^{1/3} log^48(n+U)` steps;
* for every `t' ≤ t` the insertions and deletions among the first `t'` operations take together at most their number times this;
* **memory**, before the first and after every operation, **and also inside every operation**, after each of its assignments (`mem`): the structure is in the state of `cubeSpace` after some number `s'` of assignments; its memory (`cubeMemory`) with `slotN n + 2` cells for the new array and with `extra` words is at most
  `K n log^48(n+U)`; and `cubeMemory` counts all that `cubeSpace` stores (`Space.Recent`). Between the operations `extra` is the layout (`Lay.cells`). Inside an operation it is the old layout, all steps of `editG`, which pay for the new tree beside the old one and for the list of the moves, and two entries for
  each assignment and two more, for the two lists that are made of the moves (`up`, `innerS`). `as i` are the assignments of the operation `i`, and `Gap.seqS B ((as i).take k)` is what the program does up to the assignment number `k`.

An operation that changes nothing writes the `⊥` at position 1 of the new array once more, to get a report. The structure below is the one of `Headline.CubeSpace` for `a + 1` and `e`. -/
theorem thm_space_list (a e : ℕ) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n →
    let T := side (slotN n + 1 + 3)
    let R := repetitions (slotN n + 1 + 3) (2 * (a + 1) + 8 + e)
    let w := Shared.width T (T ^ 2)
    let E := cubeSpace T (T ^ 2) R
    ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t ≤ n ^ a,
      1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
        let ω := DynLIS.Headline.ranks T (T ^ 2) words
        let pre := GapSpace.preL E ω n U xs
        let B := GapSpace.stepB E ω
        let reports := (GapList.runS U B pre.val adv t).val.2
        let c' := some (Gap.bot U) :: (cellsOf pre.val.1).map fun o => some (Gap.fill U o)
        let pol := GapSpace.polOf (Gap.advB U (GapList.advL pre.val.1 adv))
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        ((w * R + pre.cost : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 48 ∧
        (∀ i < t, GapList.isSet (GapList.ed U B pre.val adv i) → (GapList.ct U B pre.val adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 48) ∧
        (∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U B pre.val adv t', GapList.ct U B pre.val adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U B pre.val adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 48)) ∧
        let state := fun i => (GapList.runS U B pre.val adv i).val.1
        let as := fun i => Gap.inner U ((XGap.editG (state i).1 (GapList.ed U B pre.val adv i)).val.2.map GapList.up)
        let mem := fun W (extra : ℕ) => ∃ s' ≤ t * slotN n, W = (Space.reached E pol ω s' (E.start (U + 1) ω c').val []).1 ∧
          ((cubeMemory E (U + 1) c' pol T words s' + (slotN n + 2) + extra : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 48 ∧ Space.Recent (cubeSlow T (T ^ 2) R) E pol ω (U + 1) c' s'
        (∀ i ≤ t, mem (state i).2 (state i).1.lay.cells) ∧
        ∀ i < t, ∀ k ≤ (as i).length, mem (Gap.seqS B ((as i).take k) (state i).2 0).val.1 ((state i).1.lay.cells + (XGap.editG (state i).1 (GapList.ed U B pre.val adv i)).cost + (2 * (as i).length + 2)) := by
  have h := Headline.CubeSpace.1 (a + 1) e
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ, C = 2 ^ 671 * ((2 * (a + 1) + 8 + e : ℕ) : ℝ) ^ 2 ∧ 0 ≤ C := ⟨_, rfl, mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)⟩
  rw [← hC] at h
  have hK := Gap.constE_ge C 46
  have hK1 : 0 ≤ Gap.constE C 46 := by have := abs_nonneg C; linarith
  have hK0 : 0 ≤ 10 * Gap.constE C 46 := by linarith
  refine ⟨GapList.constL (10 * Gap.constE C 46) 46, fun n U hn => ?_⟩
  intro T R w E
  have hN : 2 ≤ slotN n := hn.trans (GapList.le_slotN n)
  have hB := (h (List.replicate (slotN n + 1) none) (slotN n + 1) List.length_replicate (by omega)).1
  have hB := (Gap.growth_bits hN 46 hB (y := 0) (mul_nonneg hC0 (Real.log_natCast_nonneg _))).1
  refine ⟨(GapList.grow_bits hn 46 hK0 (y := 0) (hB.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (mul_nonneg hK0 (Real.log_natCast_nonneg _))).1, fun xs hx hU adv hadv t ht => ?_⟩
  obtain ⟨g0, g2, gc, gt⟩ := XGap.startG_spec (by omega : 1 ≤ n) hx
  set G0 := (startG n xs).val with hG0
  have hl := g0.length_cells
  have hA := GapList.start_small (U := U) g0 hU
  have ok := Gap.advB_ok (GapList.advL_ok g0 hU hadv)
  have hl' : (some (Gap.bot U) :: (cellsOf G0).map fun o => some (Gap.fill U o)).length = slotN n + 1 := by rw [List.length_cons, List.length_map, hl]
  have hs : t * slotN n ≤ (slotN n + 1) ^ (a + 1) := by
    rw [pow_succ]; exact Nat.mul_le_mul (ht.trans (Nat.pow_le_pow_left ((GapList.le_slotN n).trans (Nat.le_succ _)) a)) (Nat.le_succ _)
  have g := (h (some (Gap.bot U) :: (cellsOf G0).map fun o => some (Gap.fill U o)) (slotN n + 1) hl' (by omega)).2 (U + 1) (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) (t * slotN n)
    (GapSpace.front_list_small fun v hv => hU v (g0.mem_cells hv)) (fun r => GapSpace.polOf_small ok r) hs
  have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (2 : ℝ) ≤ slotN n := by exact_mod_cast hN
  have pr : 1 - 1 / (n : ℝ) ^ e ≤ 1 - 1 / ((slotN n + 1 : ℕ) : ℝ) ^ e := by
    have : (n : ℝ) ^ e ≤ ((slotN n + 1 : ℕ) : ℝ) ^ e := pow_le_pow_left₀ h1.le (by exact_mod_cast (GapList.le_slotN n).trans (Nat.le_succ _)) e
    have := one_div_le_one_div_of_le (pow_pos h1 e) this
    linarith
  refine pr.trans (g.trans (prob_mono fun words _ hw => ?_))
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := hw
  intro ω pre B reports c' pol
  have pv : pre.val = (G0, (E.start (U + 1) ω (some (Gap.bot U) :: (cellsOf G0).map fun o => some (Gap.fill U o))).val) := by
    change (GapSpace.preL E ω n U xs).val = _
    simp only [GapSpace.preL, GapSpace.preE, val_bind, val_mapL, val_pure, ← hG0, g2]
  have pc : pre.cost ≤ (E.start (U + 1) ω (some (Gap.bot U) :: (cellsOf G0).map fun o => some (Gap.fill U o))).cost + 144 * n := by
    have := slotN_le' (by omega : 1 ≤ n)
    change (GapSpace.preL E ω n U xs).cost ≤ _
    simp only [GapSpace.preL, GapSpace.preE, cost_bind, cost_tick, cost_mapL, val_mapL, cost_pure, ← hG0, g2, hl]; omega
  have hc' : c' = some (Gap.bot U) :: (cellsOf G0).map fun o => some (Gap.fill U o) := by change _ :: (cellsOf pre.val.1).map _ = _; rw [pv]
  have hpol : pol = GapSpace.polOf (Gap.advB U (GapList.advL G0 adv)) := by change GapSpace.polOf (Gap.advB U (GapList.advL pre.val.1 adv)) = _; rw [pv]
  have hrep : reports = (GapList.runS U B pre.val adv t).val.2 := rfl
  rw [hrep, hpol, hc', pv]
  generalize hc1 : (some (Gap.bot U) :: (cellsOf G0).map fun o => some (Gap.fill U o)) = c1 at *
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
  have big : ∀ x : ℝ, x ≤ ((slotN n + 1 : ℕ) : ℝ) * (C * Real.log (((slotN n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ 46) →
      x + 288 * n ≤ GapList.constL (10 * Gap.constE C 46) 46 * n * Real.log (n + U) ^ (46 + 2) := fun x hx => by
    refine GapList.grow_prep (z := 288) hn U 46 hK0 (by linarith) ?_
    have k1 := Gap.growth hN U 46 (K := C) (m := (slotN n : ℝ)) (m' := ((slotN n + 1 : ℕ) : ℝ)) (z := 0) (Nat.cast_nonneg _) (by push_cast; linarith) (by linarith) (hx.trans (le_of_eq (by ring)))
    have k2 : 0 ≤ Gap.constE C 46 * slotN n * Real.log (slotN n + U) ^ 46 := mul_nonneg (mul_nonneg hK1 (by linarith)) (pow_nonneg (GapList.log_slotN hn U).1 _)
    linarith
  obtain ⟨b1, b2⟩ := GapSpace.bridge (E := E) (ω := ω) (W₀ := W₀) (av := Gap.advB U (GapList.advL G0 adv)) (t * slotN n)
  refine ⟨GapList.reports_list (by omega) g0 hU hadv (GapSpace.right_of_fine ok ?_), ?_, ?_⟩
  · rw [← hl, GapSpace.front_list, hc1, hl]; exact f1
  · have : ((w * R + pre.cost : ℕ) : ℝ) ≤ (cubePrep E (U + 1) c1 T words : ℝ) + 144 * n := by
      have : w * R + pre.cost ≤ cubePrep E (U + 1) c1 T words + 144 * n := by
        change w * R + pre.cost ≤ w * R + (E.start (U + 1) ω c1).cost + 144 * n
        rw [Nat.add_assoc]; exact Nat.add_le_add_left pc _
      exact_mod_cast this
    exact (this.trans (by linarith)).trans (big _ f2)
  -- memory, for any number of assignments
  have k1 := slotN_le' (by omega : 1 ≤ n)
  have mem : ∀ s' ≤ t * slotN n, ∀ extra ≤ 270 * n, ∃ s'' ≤ t * slotN n, (Gap.runL B W₀ (Gap.advB U (GapList.advL G0 adv)) s').val.1 = (Space.reached E (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) ω s'' W₀ []).1 ∧
      ((cubeMemory E (U + 1) c1 (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) T words s'' + (slotN n + 2) + extra : ℕ) : ℝ) ≤ GapList.constL (10 * Gap.constE C 46) 46 * n * Real.log (n + U) ^ (46 + 2) ∧
      Space.Recent (cubeSlow T (T ^ 2) R) E (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) ω (U + 1) c1 s'' := fun s' hs' extra hx => by
    refine ⟨s', hs', ?_, ?_, (f4 s' hs').2⟩
    · have := GapSpace.bridge_state (E := E) (ω := ω) (W₀ := W₀) (av := Gap.advB U (GapList.advL G0 adv)) s' 0
      rw [Nat.zero_add] at this
      exact this.symm
    · have : ((cubeMemory E (U + 1) c1 (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) T words s' + (slotN n + 2) + extra : ℕ) : ℝ) ≤ (cubeMemory E (U + 1) c1 (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) T words s' : ℝ) + 288 * n := by
        have : cubeMemory E (U + 1) c1 (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) T words s' + (slotN n + 2) + extra ≤ cubeMemory E (U + 1) c1 (GapSpace.polOf (Gap.advB U (GapList.advL G0 adv))) T words s' + 288 * n := by omega
        exact_mod_cast this
      exact this.trans (big _ (f4 s' hs').1)
  rw [← and_assoc]
  refine ⟨?_, fun i hi => ?_, fun i hi k hk => ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun t' h' => ?_⟩
      obtain rfl : t' = 0 := by omega
      simp [GapList.movesTo]
    set X₀ : ℝ := C * (((slotN n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((slotN n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ 46 with hX
    have k1 := Gap.growth_one hN U 46 (le_of_eq hX)
    have hX0 : 0 ≤ X₀ := by obtain ⟨x, x1, -⟩ := b2 0 (Nat.mul_pos ht0 (by omega)); exact (Nat.cast_nonneg x).trans (f3 x x1)
    have hf := Nat.floor_le hX0
    have hj : ∀ j < t * slotN n, Gap.tm B W₀ (Gap.advB U (GapList.advL G0 adv)) j ≤ ⌊X₀⌋₊ + 1 := fun j hj => by
      obtain ⟨x, x1, x2⟩ := b2 j hj
      exact x2.le.trans (Nat.succ_le_succ (Nat.le_floor (f3 x x1)))
    obtain ⟨o1, o2⟩ := GapList.grow_ops hn U 46 hK0 (z := X₀ + 6) (by linarith) (by linarith)
    refine ⟨fun i hi hs => ?_, fun t' h' => ?_⟩
    · have := GapList.set_cost (by omega) g0 hU hadv hj hi hs
      have : (GapList.ct U B (G0, W₀) adv i : ℝ) ≤ 2 * ((⌊X₀⌋₊ : ℝ) + 1 + 5) + 4 * RangeLIS.PivotAlg.lg n + 23 := by exact_mod_cast this
      exact (this.trans (by linarith)).trans o2
    · have := GapList.move_cost (by omega) g0 gc hU hadv hj h'
      refine (Nat.cast_le.2 this).trans ?_
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ o1) (Nat.cast_nonneg _)
      push_cast
      have k2 : (⌊X₀⌋₊ : ℝ) + 1 + 5 ≤ X₀ + 6 := by linarith
      gcongr
  · obtain ⟨s', h1, h2⟩ := GapList.runS_state (B := B) (T0 := W₀) (by omega) g0 hU hadv hi
    have := (GapList.runS_holds (U := U) (B := B) (T0 := W₀) (adv := adv) g0 i).words_le (by omega)
    rw [h2]; exact mem s' h1 _ (this.trans (Nat.mul_le_mul_right n (by norm_num)))
  · obtain ⟨s', h1, h2⟩ := GapList.runS_inside (B := B) (T0 := W₀) (by omega) g0 hU hadv hi hk
    rw [h2]; exact mem s' h1 _ (GapList.extra_le hn g0 i)

end RangeLIS.PaperText
