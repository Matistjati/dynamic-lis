import RangeLIS.PaperText.YGapListGrow

/-!
# Theorem 1.1 of paper 1 with insertions, deletions and empty places

The program is in `YGapListDefs.lean`. `Cube.GapList.goodL` is the whole proof for one outcome of the random bits; `YGapListSize.lean` uses it, too. An operation that inserts and deletes nothing has the bound of a single assignment **every time**; insertions and deletions have it on average, whatever other operations are between them. One insertion may write all cells, so nothing is said about a single one.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (Edit Holds cellsOf credit)

namespace Cube.GapList

/-- **The layout and the stored array** at the start. -/
theorem layS_spec {n : ℕ} (hn : 2 ≤ n) (U : ℕ) {xs : List (Option ℤ)} (hx : xs.length ≤ n) : Holds n xs (layS n xs).val.1 ∧ credit n (layS n xs).val.1 = 0 ∧
    Cells (cubePar (slotN n) U) (arrOf (cellsOf (layS n xs).val.1)) (layS n xs).val.2 ∧ (layS n xs).cost ≤ 144 * n := by
  obtain ⟨h1, h2, h3, h4⟩ := XGap.startG_spec (by omega : 1 ≤ n) hx
  have hN := slotN_le' (by omega : 1 ≤ n)
  have hl := h1.length_cells
  have e : (layS n xs).val = ((XGap.startG n xs).val, (none :: cellsOf (XGap.startG n xs).val).toArray) := by simp only [layS, val_bind, val_pure, val_toArrayL, h2]
  rw [e]
  refine ⟨h1, h3, ⟨?_, fun h a1 a2 => ?_⟩, ?_⟩
  · rw [List.size_toArray, List.length_cons, hl]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have a2 : k + 1 ≤ slotN n := a2
    have a3 : k < (cellsOf (XGap.startG n xs).val).length := by omega
    dsimp only
    rw [getElem!_pos _ _ (by rw [List.size_toArray, List.length_cons]; omega), List.getElem_toArray, List.getElem_cons_succ, arrOf, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, List.getElem?_eq_getElem a3]; rfl
  · simp only [layS, cost_bind, cost_tick, cost_pure, cost_toArrayL, h2, List.length_cons, hl]; omega

/-- **What the old program does for one outcome `ω` of the random bits, said of lists.** The old program runs for `slotN n + 1` positions and `U + 1`, with the adversary `advB U (advL G0 adv)`, for `t · slotN n` assignments. -/
theorem goodL {n U Q C t : ℕ} (hn : 2 ≤ n) {K : ℝ} {xs : List (Option ℤ)} (hx : xs.length ≤ n) (hU : ∀ v, some v ∈ xs → |v| ≤ U) {adv : List ℕ → Edit} (hadv : IsAdvL U adv)
    {ω : Coins (Gap.par (slotN n) U).M Q} (h : let A := Gap.front U (arrOf (cellsOf (layS n xs).val.1)); let av := Gap.advB U (advL (layS n xs).val.1 adv)
      let pre := Whole.cubePreW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q ω (Gap.frontS U (slotN n) (layS n xs).val.2).val
      let run := Whole.cubeRunW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q pre.val av
      (∀ i < t * slotN n, (run (t * slotN n)).val.2[i]? = some (lisArr (slotN n + 1) (arrAt A av (run (t * slotN n)).val.2 (i+1)))) ∧
      (pre.cost : ℝ) ≤ K * ((slotN n + 1 : ℕ) : ℝ) * Real.log (((slotN n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C ∧
      ∀ i < t * slotN n, ((Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q pre.val.1 (av (run i).val.2) (run i).val.1).cost : ℝ) ≤
        K * (((slotN n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((slotN n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C) :
    let pre := preW n partsT U Q ω xs
    let assign := Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q pre.val.1
    let reports := (runS U assign pre.val.2 adv t).val.2
    (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (listAt n xs adv reports (i+1))))) ∧
    (pre.cost : ℝ) ≤ constL (5 * Gap.constE K C) C * n * Real.log (n + U) ^ (C + 2) ∧
    (∀ i < t, isSet (ed U assign pre.val.2 adv i) → (ct U assign pre.val.2 adv i : ℝ) ≤ constL (5 * Gap.constE K C) C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (C + 2)) ∧
    ∀ t' ≤ t, ((∑ i ∈ movesTo U assign pre.val.2 adv t', ct U assign pre.val.2 adv i : ℕ) : ℝ) ≤ #(movesTo U assign pre.val.2 adv t') * (constL (5 * Gap.constE K C) C * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ (C + 2)) := by
  have hK := Gap.constE_ge K C
  have hK0 : 0 ≤ 5 * Gap.constE K C := by have := abs_nonneg K; linarith
  have hN : 2 ≤ slotN n := hn.trans (le_slotN n)
  obtain ⟨-, -, m3⟩ := Gap.five_le hN U K C
  obtain ⟨g0, gc, ga, gt⟩ := layS_spec hn U hx
  set G0 := (layS n xs).val.1
  obtain ⟨f1, f2, -⟩ := Gap.frontS_spec (U := U) ga
  obtain ⟨g1, g2, g3⟩ := h
  have hn1 : (2 : ℝ) ≤ slotN n := by exact_mod_cast hN
  set T := Whole.cubePreW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q ω (Gap.frontS U (slotN n) (layS n xs).val.2).val with hT
  have p : (preW n partsT U Q ω xs).val = (T.val.1, G0, T.val.2) := by simp only [preW, Gap.preW, val_bind, val_pure]; rfl
  have c : (preW n partsT U Q ω xs).cost = (layS n xs).cost + (slotN n + 2 + T.cost) := by
    simp only [preW, Gap.preW, cost_bind, cost_pure, val_bind, f2]; rfl
  simp only [Gap.runW_runL] at g1 g3
  intro pre assign reports
  have hp : pre.val = (T.val.1, G0, T.val.2) := p
  have ha : assign = Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q T.val.1 := by change Whole.cubeAssignW _ _ _ Q pre.val.1 = _; rw [hp]
  have hr : reports = (runS U assign (G0, T.val.2) adv t).val.2 := by change (runS U assign pre.val.2 adv t).val.2 = _; rw [hp]
  rw [hr, hp, ha]
  set X : ℝ := K * (((slotN n + 1 : ℕ) : ℝ)) ^ (1/3 : ℝ) * Real.log (((slotN n + 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ)) ^ C with hX
  have b1 := Gap.growth_one hN U C (le_of_eq hX)
  refine ⟨reports_list (by omega) g0 hU hadv g1, ?_, ?_⟩
  · have b2 := (Gap.growth hN U C (m := (slotN n : ℝ)) (Nat.cast_nonneg _) (by push_cast; linarith) (z := ((slotN n + 2 : ℕ) : ℝ)) (by push_cast; linarith) g2).trans (m3 _ (by linarith))
    have b3 : 10 ≤ 5 * Gap.constE K C * Real.log (n + U) ^ C := by
      obtain ⟨-, -, k1, -⟩ := Gap.logs hn U
      have k2 := pow_le_pow_left₀ Gap.log_two_pos.le k1 C
      have k3 : 0 < Real.log 2 ^ C := pow_pos Gap.log_two_pos C
      have k4 : 2 * (Real.log 2 ^ C)⁻¹ ≤ Gap.constE K C := by unfold Gap.constE; have := abs_nonneg K; have : 0 ≤ |K| * 2 ^ (C + 2) := by positivity
                                                              linarith
      have k5 : 2 ≤ Gap.constE K C * Real.log (n + U) ^ C := by
        calc (2 : ℝ) = 2 * (Real.log 2 ^ C)⁻¹ * Real.log 2 ^ C := by field_simp
          _ ≤ _ := mul_le_mul k4 k2 k3.le (by linarith [abs_nonneg K])
      linarith
    have b4 := grow_prep (z := 144) hn U C hK0 (by linarith) b2
    have b5 : (pre.cost : ℝ) ≤ (T.cost : ℝ) + ((slotN n + 2 : ℕ) : ℝ) + 144 * n := by
      have : pre.cost ≤ T.cost + (slotN n + 2) + 144 * n := by change (preW n partsT U Q ω xs).cost ≤ _; rw [c]; omega
      exact_mod_cast this
    exact b5.trans b4
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun t' h' => ?_⟩
      obtain rfl : t' = 0 := by omega
      simp [movesTo]
    have hX0 : 0 ≤ X := (Nat.cast_nonneg _).trans (g3 0 (Nat.mul_pos ht0 (by omega)))
    have hf := Nat.floor_le hX0
    have hj : ∀ j < t * slotN n, Gap.tm (Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q T.val.1) T.val.2 (Gap.advB U (advL G0 adv)) j ≤ ⌊X⌋₊ := fun j hj => Nat.le_floor (g3 j hj)
    obtain ⟨o1, o2⟩ := grow_ops hn U C hK0 (z := X + 5) (by linarith) b1
    refine ⟨fun i hi hs => ?_, fun t' h' => ?_⟩
    · have := set_cost (by omega) g0 hU hadv hj hi hs
      have : (ct U (Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q T.val.1) (G0, T.val.2) adv i : ℝ) ≤ 2 * ((⌊X⌋₊ : ℝ) + 5) + 4 * lg n + 23 := by exact_mod_cast this
      exact (this.trans (by linarith)).trans o2
    · have := move_cost (by omega) g0 gc hU hadv hj h'
      refine (Nat.cast_le.2 this).trans ?_
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ o1) (Nat.cast_nonneg _)
      push_cast
      gcongr

end Cube.GapList

/-- **Theorem 1.1 of paper 1 for lists**, with insertions, deletions, assignments and operations that empty a place. The list never has more than `n` places, and some may be empty, at the start too. The adversary chooses every operation (`XGap.Edit`) from the reports so far. With probability at least `1 - n^{-B₀}`, for `t ≤ n^{B₀}` operations:

* all `t` reports are right: `lis` of the values of the list, in order (`RangeLIS/Spec.lean`, brute force);
* preprocessing takes at most `K n log^C(n+U)` steps;
* **every single** operation that assigns to a place or empties it (`isSet`) takes at most `K n^{1/3} log^C(n+U)` steps, with its report;
* for every `t' ≤ t` the insertions and deletions among the first `t'` operations (`movesTo t'`) take together at most their number times this. With the `t'` at which the insertion or deletion number `k` has happened: the first `k` of them take `k` times this.

`ct i` is the time of the operation number `i`, `ed i` this operation, both numbered from 0. An operation that changes nothing (a place that does not exist, an insertion into a full list) has a report, too: the program writes the `⊥` at position 1 of the new array once more, since only an assignment gives a
length. The structure below is the one of `thm_cube_text` for `B₀ + 1`. -/
theorem thm_cube_list : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (Gap.par (slotN n) U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧ (Q : ℝ) ≤ K * Real.log n ∧
    ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Coins (Gap.par (slotN n) U).M Q =>
        let pre := GapList.preW n partsT U Q ω xs
        let assign := Whole.cubeAssignW partsT (Gap.par (slotN n) U) (Gap.par_one (slotN n) U) Q pre.val.1
        let reports := (GapList.runS U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt n xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (GapList.ed U assign pre.val.2 adv i) → (GapList.ct U assign pre.val.2 adv i : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U assign pre.val.2 adv t', GapList.ct U assign pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U assign pre.val.2 adv t') * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) := by
  obtain ⟨C, h⟩ := thm_cube_text
  refine ⟨C + 2, fun B0 hB => ?_⟩
  obtain ⟨K, h⟩ := h (B0 + 1) (by linarith)
  have hK := Gap.constE_ge K C
  have hK0 : 0 ≤ 5 * Gap.constE K C := by have := abs_nonneg K; linarith
  refine ⟨GapList.constL (5 * Gap.constE K C) C, fun n U hn => ?_⟩
  have hN : 2 ≤ slotN n := hn.trans (GapList.le_slotN n)
  obtain ⟨Q, q1, q2, h⟩ := h (slotN n + 1) (U + 1) (by omega)
  obtain ⟨q1, q2⟩ := Gap.growth_bits hN C q1 q2
  obtain ⟨m1, m2, -⟩ := Gap.five_le hN U K C
  obtain ⟨q1, q2⟩ := GapList.grow_bits hn C hK0 (q1.trans m1) (q2.trans m2)
  refine ⟨Q, q1, q2, fun xs hx hU adv hadv t ht => ?_⟩
  obtain ⟨t1, t2⟩ := GapList.horizon_list hn hB ht
  obtain ⟨g0, -, ga, -⟩ := GapList.layS_spec hn U hx
  have hA := GapList.start_small (U := U) g0 hU
  have ok := GapList.advL_ok g0 hU hadv
  obtain ⟨f1, -, -⟩ := Gap.frontS_spec (U := U) ga
  refine t2.trans ((h _ (Gap.front_small hA) _ f1 _ (Gap.advB_ok ok) (t * slotN n) t1).trans (Pr_mono fun ω hω => ?_))
  exact GapList.goodL hn hx hU hadv ⟨hω.1.2, hω.2.1, hω.2.2.1⟩

end RangeLIS.PaperText
