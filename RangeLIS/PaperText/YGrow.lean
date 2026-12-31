import RangeLIS.PaperText.YGrowConst
import RangeLIS.PaperText.YGapListSize

/-!
# `cor:growth` for the whole array (Theorem 1.1 of paper 1)

The structures of `thm_cube_list` in the program of `YGrowDefs.lean`. `thm_cube_grow_small` says in addition how large the stored numbers are; `thm_cube_grow` is the same without this.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit startG)

namespace Cube.GrowList

/-- **The structures of `thm_cube_list`.** `Q N` is the number of random numbers for lists of at most `N` places; it is given for each `N`. Preprocessing draws them bit by bit (`drawS`), and this is counted. -/
noncomputable def cubeFam (U : ℕ) (Q : ℕ → ℕ) : Fam where
  Mem _ := Array ℕ
  St N := WSt (Gap.par (slotN N) U) (Q N) (Whole.cubeScores partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U)) (Whole.cubeDict partsT (Gap.par (slotN N) U))
  need N := Q N * bits (Gap.par (slotN N) U).M
  start N u xs := GapList.preW N partsT U (Q N) (rows _ _ u) xs
  step N x := Whole.cubeAssignW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (Q N) x

/-- All `t + 1` builds together: "`2 n^B (2n)^{-2B} ≤ n^{-B}`". -/
theorem builds_prob {n t : ℕ} (hn : 2 ≤ n) {B0 : ℝ} (hB : 1 ≤ B0) (ht : (t : ℝ) ≤ (n : ℝ) ^ B0) : ((t : ℝ) + 1) * ((2 * n : ℕ) : ℝ) ^ (-(2 * B0)) ≤ (n : ℝ) ^ (-B0) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ B0 := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
  have e : ((2 * n : ℕ) : ℝ) ^ (-(2 * B0)) = (2 : ℝ) ^ (-(2 * B0)) * ((n : ℝ) ^ (-B0) * (n : ℝ) ^ (-B0)) := by
    rw [Nat.cast_mul, Real.mul_rpow (by norm_num) h0.le, ← Real.rpow_add h0]; congr 2; ring
  have h2 : (2 : ℝ) ^ (-(2 * B0)) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (-(2 * B0)) ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h3 : 0 < (n : ℝ) ^ (-B0) := Real.rpow_pos_of_pos h0 _
  have h4 : (n : ℝ) ^ B0 * (n : ℝ) ^ (-B0) = 1 := by rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero]
  have h5 : 0 < (2 : ℝ) ^ (-(2 * B0)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [e]
  calc ((t : ℝ) + 1) * ((2 : ℝ) ^ (-(2 * B0)) * ((n : ℝ) ^ (-B0) * (n : ℝ) ^ (-B0))) ≤ (2 * (n : ℝ) ^ B0) * (1 / 4 * ((n : ℝ) ^ (-B0) * (n : ℝ) ^ (-B0))) := by gcongr; linarith
    _ = 1 / 2 * ((n : ℝ) ^ B0 * (n : ℝ) ^ (-B0)) * (n : ℝ) ^ (-B0) := by ring
    _ ≤ _ := by rw [h4]; linarith

/-- The size of the stored numbers between the operations: the layout, and the structure (`thm_cube_list_small`). -/
def CubeNums (U c' : ℕ) (Q : ℕ → ℕ) (N : ℕ) (x : Array ℕ) (S : GapSt × WSt (Gap.par (slotN N) U) (Q N) (Whole.cubeScores partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U)) (Whole.cubeDict partsT (Gap.par (slotN N) U))) : Prop :=
  GapList.GapNums (max (12 * N) (U + 1)) S.1 ∧ Whole.Sizes.stateW ((slotN N + U + 4) ^ c') (((slotN N + U + 4) ^ c' : ℕ) : ℕ∞) (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (Q N) (x, S.2)

/-- What `thm_cube_list_small` says is what `Fine` asks for. -/
theorem cube_fine {U N C c' t : ℕ} (hN : 2 ≤ N) {Q : ℕ → ℕ} {K₁ : ℝ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {u : Fin (Q N * bits (Gap.par (slotN N) U).M) → Fin 2}
    (h : let pre := GapList.preW N partsT U (Q N) (rows _ _ u) xs
        let assign := Whole.cubeAssignW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (Q N) pre.val.1
        let reports := (GapList.runS U assign pre.val.2 adv t).val.2
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt N xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K₁ * N * Real.log (N + U) ^ C ∧
        (∀ i < t, GapList.isSet (GapList.ed U assign pre.val.2 adv i) → (GapList.ct U assign pre.val.2 adv i : ℝ) ≤ K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C) ∧
        ∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U assign pre.val.2 adv t', GapList.ct U assign pre.val.2 adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U assign pre.val.2 adv t') * (K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C))
    (sz : let pre := GapList.preW N partsT U (Q N) (rows _ _ u) xs
        ∀ i ≤ t, CubeNums U c' Q N pre.val.1 (GapList.runS U (Whole.cubeAssignW partsT (Gap.par (slotN N) U) (Gap.par_one (slotN N) U) (Q N) pre.val.1) pre.val.2 adv i).val.1) :
    Fine (cubeFam U Q) U N (CubeNums U c' Q N) (fun _ _ _ => True) (|K₁| * N * Real.log (N + U) ^ C) (|K₁| * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C) xs adv t u := by
  obtain ⟨u1, u2, u3, u4⟩ := h
  have hK1 := le_abs_self K₁
  have l0 : 0 ≤ Real.log ((N : ℝ) + U) ^ C := by
    have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact pow_nonneg (Real.log_nonneg (by linarith)) C
  have x1 : K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C ≤ |K₁| * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C := by gcongr
  have x2 : K₁ * (N : ℝ) * Real.log (N + U) ^ C ≤ |K₁| * (N : ℝ) * Real.log (N + U) ^ C := by gcongr
  generalize |K₁| * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C = y1 at *
  generalize |K₁| * (N : ℝ) * Real.log (N + U) ^ C = y2 at *
  generalize K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ C = z1 at *
  exact ⟨u1, u2.trans x2, fun i hi hs => (u3 i hi hs).trans x1, fun k hk => (u4 k hk).trans (mul_le_mul_of_nonneg_left x1 (Nat.cast_nonneg _)), sz, fun _ _ => trivial⟩

end Cube.GrowList

open Cube.GrowList

/-- **`thm_cube_grow` with the size of the stored numbers.** With the same probability, together with all that `thm_cube_grow` says: between the operations, before the first and after every one, the structure is one for `2ℓ` places, `ℓ = size ≤ 2 max(n, m)`; all numbers of the layout are at most `max (24ℓ) (U+1)`, and all numbers of the structure, `unpaid` of the cost model included, at most a fixed power of `slotN (2ℓ) + U + 4`,
where `slotN N ≤ 12 N`. -/
theorem thm_cube_grow_small : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ (K : ℝ) (c' : ℕ), ∀ U : ℕ, ∃ Q : ℕ → ℕ, let F := cubeFam U Q
    (∀ N, 2 ≤ N → 4 * (F.need N : ℝ) ≤ K * Real.log N ^ 2) ∧
    ∀ n, 2 ≤ n → ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 → ∀ m : ℕ, (t + 1) * (K * Real.log (n + t) ^ 2) ≤ m →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := buildS F n (stream ω) xs
        let reports := (runG F U n pre.val adv t).val.2
        let bound := fun i => opB K C U n (freeAt xs adv reports i).length
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (freeAt xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (ged F U n pre.val adv i) → (gct F U n pre.val adv i : ℝ) ≤ bound i) ∧
        (∀ t' ≤ t, ∑ i ∈ movesG F U n pre.val adv t', (gct F U n pre.val adv i : ℝ) ≤ ∑ i ∈ movesG F U n pre.val adv t', bound i) ∧
        ∀ i ≤ t, (gst F U n pre.val adv i).size ≤ 2 * max n (freeAt xs adv reports i).length ∧
          CubeNums U c' Q (2 * (gst F U n pre.val adv i).size) (gst F U n pre.val adv i).mem ((gst F U n pre.val adv i).lay, (gst F U n pre.val adv i).st) := by
  obtain ⟨C, h⟩ := thm_cube_list_small
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨K₁, c', h⟩ := h (2 * B0) (by linarith)
  have hK : 0 ≤ |K₁| := abs_nonneg K₁
  have hK1 := le_abs_self K₁
  have g1 : (1 : ℝ) ≤ 4 ^ C := one_le_pow₀ (by norm_num)
  have g2 : 10 * |K₁| + 247 ≤ growK |K₁| C := le_mul_of_one_le_right (by linarith) g1
  refine ⟨growK |K₁| C, c', fun U => ?_⟩
  choose q q1 q2 q3 using fun N : { N : ℕ // 2 ≤ N } => h N.1 U N.2
  refine ⟨fun N => if hN : 2 ≤ N then q ⟨N, hN⟩ else 0, ?_⟩
  intro F
  have need : ∀ N, 2 ≤ N → (F.need N : ℝ) ≤ |K₁| * Real.log N ^ 2 := fun N hN => by
    have e : F.need N = q ⟨N, hN⟩ * bits (Gap.par (slotN N) U).M := by change (if hN : 2 ≤ N then q ⟨N, hN⟩ else 0) * _ = _; rw [dif_pos hN]
    rw [e]
    exact (q1 ⟨N, hN⟩).trans (mul_le_mul_of_nonneg_right hK1 (sq_nonneg _))
  refine ⟨fun N hN => (mul_le_mul_of_nonneg_left (need N hN) zero_le_four).trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))), fun n hn xs hx hU adv hadv t ht m hm => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have L := laws (F := F) (U := U) (n := n) (J₁ := CubeNums U c' _) (J₂ := fun _ _ _ _ => True) (K₀ := |K₁|) (δ := ((2 * n : ℕ) : ℝ) ^ (-(2 * B0))) (C := C) (T := t) hn hK
    (fun N u xs _ => by change (GapList.preW N partsT U _ (rows _ _ u) xs).val.2.1 = _; simp only [GapList.preW, GapList.layS, val_bind, val_pure])
    (fun N hN xs hx hU adv hadv t' ht' => ?_) need
  · have z := grow_good L (Real.rpow_nonneg (Nat.cast_nonneg _) _) t le_rfl xs hU (by rw [max_eq_left hx]) adv hadv m ?_
    · have b := builds_prob hn hB ht
      refine (by linarith : (1 : ℝ) - (n : ℝ) ^ (-B0) ≤ _).trans (z.trans (Pr_mono fun ω hω => ?_))
      obtain ⟨o1, o2, o3, o6⟩ := good_out hω
      have o4 := hω.start
      rw [max_eq_left hx] at o4
      refine ⟨o1, o4.trans (start_bound hK hn C U), o2, o3, fun i hi => ?_⟩
      have fit : Fits F n (CubeNums U c' _) (gls F U n (buildS F n (stream ω) xs).val xs adv i).length (gst F U n (buildS F n (stream ω) xs).val adv i) := by
        rcases Nat.lt_or_eq_of_le hi with g | rfl
        · exact hω.run.fits i g
        · exact hω.last
      rw [← o6 i hi]
      exact ⟨fit.1.2, fit.2⟩
    · have b0 : 0 ≤ 4 * |K₁| * Real.log (n + t) ^ 2 := by positivity
      have b1 := Nat.floor_le b0
      have : (((t + 1) * ⌊4 * |K₁| * Real.log (n + t) ^ 2⌋₊ : ℕ) : ℝ) ≤ m := by
        push_cast
        refine le_trans ?_ hm
        refine mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (by positivity)
      exact_mod_cast this
  · -- the structure for `N` places
    have hN2 : 2 ≤ N := by omega
    have r1 : ((2 * n : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    have r2 : (n : ℝ) ≤ N := by push_cast at r1; linarith
    have t2 : (t' : ℝ) ≤ (N : ℝ) ^ (2 * B0) := by
      calc (t' : ℝ) ≤ t := by exact_mod_cast ht'
        _ ≤ (n : ℝ) ^ B0 := ht
        _ ≤ (N : ℝ) ^ B0 := Real.rpow_le_rpow (by linarith) r2 (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (n1.trans r2) (by linarith)
    obtain ⟨p0, p⟩ := q3 ⟨N, hN2⟩ xs hx hU adv hadv t' t2
    have pr : 1 - ((2 * n : ℕ) : ℝ) ^ (-(2 * B0)) ≤ 1 - (N : ℝ) ^ (-(2 * B0)) := sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by push_cast; linarith) r1 (by linarith)) 1
    have e : q ⟨N, hN2⟩ = (fun N => if hN : 2 ≤ N then q ⟨N, hN⟩ else 0) N := by dsimp only; rw [dif_pos hN2]
    rw [e] at p0 p
    refine pr.trans (p.trans ?_)
    rw [← Pr_equiv (rows ((fun N => if hN : 2 ≤ N then q ⟨N, hN⟩ else 0) N) (bits (Gap.par (slotN N) U).M))]
    exact Pr_mono fun u hu => cube_fine hN2 hu.1 fun i hi => ⟨((p0 _).1 i hi).2, hu.2 _ ((p0 _).1 i hi).1⟩

/-- **`cor:growth` for Theorem 1.1 of paper 1**: lists without a greatest length. The list has at most `n` places at the start. Let `mᵢ` be the number of places before the operation number `i` (from 0), and `Mᵢ = max(n, mᵢ)`. The adversary chooses every operation (`XGap.Edit`: insert, delete, assign, empty) from the reports so far.
There are `t ≤ n^{B₀}` operations. The random bits are one row of `m` bits, which the builds read in turn, every build new ones; `m` is any number of at least `(t+1) K log²(n+t)`. That is enough: there are at most `t+1` builds, each for `N ≤ 2(n+t)` places, and such a build reads `need N ≤ (K/4) log² N ≤ K log²(n+t)` bits.
With probability at least `1 - n^{-B₀}` over this row **all of the following holds together, over all builds**, answers and times:

* all `t` reports are right: `lis` of the values of the list, in order (brute force);
* preprocessing takes at most `K n log^C(n+U)` steps;
* **every single** operation that assigns to a place or empties it takes at most `K Mᵢ^{1/3} log^C(Mᵢ+U)` steps, with its report;
* for every `t' ≤ t` the insertions and deletions among the first `t'` operations take together at most the **sum of their bounds** `K Mᵢ^{1/3} log^C(Mᵢ+U)`, all builds included.

`Q N`, the number of random numbers for at most `N` places, is given for each `N`, as in `thm_cube_list`. -/
theorem thm_cube_grow : ∃ C : ℕ, ∀ B0 : ℝ, 1 ≤ B0 → ∃ K : ℝ, ∀ U : ℕ, ∃ Q : ℕ → ℕ, let F := cubeFam U Q
    (∀ N, 2 ≤ N → 4 * (F.need N : ℝ) ≤ K * Real.log N ^ 2) ∧
    ∀ n, 2 ≤ n → ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 → ∀ m : ℕ, (t + 1) * (K * Real.log (n + t) ^ 2) ≤ m →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := buildS F n (stream ω) xs
        let reports := (runG F U n pre.val adv t).val.2
        let bound := fun i => opB K C U n (freeAt xs adv reports i).length
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (freeAt xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, GapList.isSet (ged F U n pre.val adv i) → (gct F U n pre.val adv i : ℝ) ≤ bound i) ∧
        ∀ t' ≤ t, ∑ i ∈ movesG F U n pre.val adv t', (gct F U n pre.val adv i : ℝ) ≤ ∑ i ∈ movesG F U n pre.val adv t', bound i := by
  obtain ⟨C, h⟩ := thm_cube_grow_small
  refine ⟨C, fun B0 hB => ?_⟩
  obtain ⟨K, c', h⟩ := h B0 hB
  refine ⟨K, fun U => ?_⟩
  obtain ⟨Q, h1, h2⟩ := h U
  exact ⟨Q, h1, fun n hn xs hx hU adv hadv t ht m hm => (h2 n hn xs hx hU adv hadv t ht m hm).trans (Pr_mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1⟩)⟩

end RangeLIS.PaperText
