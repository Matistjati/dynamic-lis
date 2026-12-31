import RangeLIS.PaperText.AStatic

set_option linter.style.longLine false

/-!
# Section 2 of paper 1, `lem:static`: the program for `T₀` is the proof of the text

"Replace the heights by their ranks `1,…,m`, and let `B[i]` be the index in `w` of the height with rank `i`. … Two binary searches find the ends of this subarray, and the structure for static
range-LIS answers in `O(log(m+2))` time."

`Corridor.kerBuild` sorts the heights and builds the static structure for `B` (`build_ranks`, `rankArray`); `Corridor.kerAt` makes two binary searches and asks the static structure once
(`ask_ranks`). So the procedure is the one of the text. The structure for static range-LIS itself is not the cited one: it is the library's `wBuild`, `wQuery` (`static_structure`), which takes
the numbers `φ(s)` from a kernel (`phi_counts`) and counts with a wavelet tree. (The line about `lem:static` in `MAP_A.md` says "other procedure"; that is wrong.)
-/

namespace RangeLIS.PaperText.Cube.Static

open RangeLIS RangeLIS.PaperText Steps SqrtAlg

/-! ### The array `B` of the program -/

/-- The word as an array of cells, as `kerBuild` makes it. -/
def cellsOf (w : List ℕ) : Array (Option ℤ) := (w.map fun h : ℕ => (some (h : ℤ) : Option ℤ)).toArray

/-- "let `B[i]` be the index in `w` of the height with rank `i`" (from 0): the indices in the order of the heights. The program sorts the pairs (index, height). -/
def ranksOf (w : List ℕ) : List ℕ := (keySort (cellPts (cellsOf w) 0 w.length).val).map Prod.fst

/-- A list of numbers as an array for the static structure. -/
def asArray (l : List ℕ) : RangeLIS.Arr := l.map fun j : ℕ => (some (j : ℤ) : Option ℤ)

theorem cellPts_word (A : Array (Option ℤ)) : ∀ (w : List ℕ) (lo : ℕ), (∀ i (h : i < w.length), A.getD (lo + i) none = some ((w[i] : ℕ) : ℤ)) →
    (cellPts A lo w.length).val = (w.zipIdx lo).map fun x => (x.2, (x.1 : ℤ))
  | [], _, _ => rfl
  | h :: w, lo, hA => by
    have ih := cellPts_word A w (lo + 1) fun i hi => by
      have := hA (i + 1) (by simpa using hi)
      rw [show lo + 1 + i = lo + (i + 1) by omega, this]; rfl
    have h0 := hA 0 (by simp)
    rw [Nat.add_zero] at h0
    simp only [List.length_cons, cellPts, val_bind, val_pure, ih, h0, List.zipIdx_cons, List.map_cons]
    rfl

theorem points_word (w : List ℕ) : (cellPts (cellsOf w) 0 w.length).val = w.zipIdx.map fun x => (x.2, (x.1 : ℤ)) := by
  refine cellPts_word _ w 0 fun i h => ?_
  simp [cellsOf, Array.getD_eq_getD_getElem?, h]

/-- `B` is the array of ranks of the text (`IsRankArray`: all indices, in the order of their heights). -/
theorem rankArray (w : List ℕ) (hw : IsWord w) : IsRankArray w (ranksOf w) := by
  have hp := keySort_perm (cellPts (cellsOf w) 0 w.length).val
  constructor
  · refine (hp.map Prod.fst).trans (List.Perm.of_eq ?_)
    rw [points_word, List.map_map, List.zipIdx_eq_zip_range', List.range_eq_range']
    exact List.map_snd_zip (by simp)
  · unfold ranksOf
    rw [List.pairwise_map]
    have hval : ∀ p ∈ keySort (cellPts (cellsOf w) 0 w.length).val, ((w.getD p.1 0 : ℕ) : ℤ) = p.2 ∧ p.1 < w.length := fun p h => by
      have h := hp.mem_iff.1 h
      rw [points_word, List.mem_map] at h
      obtain ⟨⟨x, i⟩, h1, rfl⟩ := h
      have h2 := List.mem_zipIdx_iff_getElem?.1 h1
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
      refine ⟨?_, h3⟩
      simp only [List.getD_eq_getElem?_getD, h2, Option.getD_some]
    have hnd : (keySort (cellPts (cellsOf w) 0 w.length).val).Nodup := hp.nodup_iff.2 (nodup_of_pw (cellPts_pairwise _ _ _))
    refine ((keySort_sorted _).and hnd).imp_of_mem fun {p q} hp' hq' ⟨h1, h2⟩ => ?_
    obtain ⟨a1, a2⟩ := hval p hp'
    obtain ⟨b1, b2⟩ := hval q hq'
    have hne : key p ≠ key q := fun h => h2 (key_inj h)
    rcases (key_lt_iff p q).1 (lt_of_le_of_ne h1 hne) with h | ⟨h, h'⟩
    · omega
    · exfalso
      have e : w[p.1] = w[q.1] := by
        have c1 : w.getD p.1 0 = w[p.1] := by simp [List.getD_eq_getElem?_getD, a2]
        have c2 : w.getD q.1 0 = w[q.1] := by simp [List.getD_eq_getElem?_getD, b2]
        rw [← c1, ← c2]; omega
      have := (List.Nodup.getElem_inj_iff hw.nodup).1 e
      omega

/-! ### Build and ask -/

/-- **The build**: the heights in sorted order, and the structure for static range-LIS for the array `B`. -/
theorem build_ranks (w : List ℕ) : (Corridor.kerBuild w).val.idx = (wBuild (asArray (ranksOf w))).val ∧
    (Corridor.kerBuild w).val.keys = (nodeKeys (cellPts (cellsOf w) 0 w.length).val).toArray := by
  have h := mkWin_holds (cellsOf w) 0 w.length
  refine ⟨?_, h.keys_eq⟩
  change (mkWin (cellsOf w) 0 w.length).val.idx = _
  rw [h.idx_eq, asArray, ranksOf, List.map_map]; rfl

/-- A first part that is found by a search is counted by its test. -/
theorem countP_of_prefix {α : Type*} (p : α → Bool) (l : List α) {i : ℕ} (hi : i ≤ l.length) (h : ∀ q (hq : q < l.length), q < i ↔ p l[q] = true) : l.countP p = i := by
  have h1 : (l.take i).countP p = i := by
    rw [List.countP_eq_length.2, List.length_take, min_eq_left hi]
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_take] at hq
    rw [List.getElem_take]; exact (h q (by omega)).1 (by omega)
  have h2 : (l.drop i).countP p = 0 := List.countP_eq_zero.2 fun a ha => by
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_drop] at hq
    rw [List.getElem_drop]
    exact fun h' => absurd ((h (i + q) (by omega)).2 h') (by omega)
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.countP_append, h1, h2, Nat.add_zero]

/-- "Two binary searches find the ends of this subarray": the search counts the heights `≤ y`, in `log₂ m + 2` steps. -/
theorem search_counts (w : List ℕ) (y : ℕ) : (rankN (Corridor.kerBuild w).val (y : ℤ)).val = w.countP (· ≤ y) ∧
    (rankN (Corridor.kerBuild w).val (y : ℤ)).cost ≤ Nat.log 2 w.length + 2 := by
  have h : WinHolds (Corridor.kerBuild w).val (cellPts (cellsOf w) 0 w.length).val := mkWin_holds (cellsOf w) 0 w.length
  refine ⟨?_, rankN_cost h (by rw [points_word]; simp) _⟩
  obtain ⟨h1, h2⟩ := rankN_spec h y
  have h3 := countP_of_prefix (fun k => decide (valK k ≤ (y : ℤ))) _ h1 fun q hq => by rw [h2 q hq]; simp
  rw [← h3, nodeKeys, List.countP_map, (keySort_perm _).countP_eq, points_word, List.countP_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 w, List.countP_map]
  refine List.countP_congr fun x _ => ?_
  have : valK (key (x.2, (x.1 : ℤ))) = x.1 := rfl
  simp only [Function.comp, this, decide_eq_true_eq]; omega

/-- **The question**: `T_w(x,z)` is one question to the static structure, for the subarray of `B` between the two ends (`0` if it is empty). -/
theorem ask_ranks (w : List ℕ) (x z : ℕ) : (Corridor.kerAt (Corridor.kerBuild w).val x z).val =
    if w.countP (· ≤ x) < w.countP (· ≤ z) then
      ((wQuery (wBuild (asArray (ranksOf w))).val (w.countP (· ≤ x)) (w.countP (· ≤ z) - 1)).val : ℤ) else 0 := by
  change (winN (some (Corridor.kerBuild w).val) x z).val = _
  simp only [winN, val_bind, val_ite, val_pure, (search_counts w x).1, (search_counts w z).1, (build_ranks w).1]

/-- **The structure for static range-LIS** that stands in for the cited one, with its bounds: for an array with `m` cells it is built in `O((m+1) log² m)` steps and answers in `O(log m)`. -/
theorem static_structure (a : RangeLIS.Arr) : (wBuild a).cost ≤ 110 * (a.length + 1) * (Nat.log 2 a.length + 1) ^ 2 ∧
    ∀ l r, (wQuery (wBuild a).val l r).val = rangeLis a l r ∧ (wQuery (wBuild a).val l r).cost ≤ 7 * (Nat.log 2 a.length + 1) :=
  ⟨wBuild_cost a, fun l r => ⟨wQuery_correct a l r, wQuery_cost a l r⟩⟩

/-- `φ(s)` for `s = 1,…,m`, as the program gets it from the kernel: `m+1` if the kernel has no partner for `s`. -/
def phi (a : RangeLIS.Arr) : List (ℕ × ℕ) := (sKernel a).1.1.map fun e => (e.1, e.2.getD (a.length + 1))

/-- "it computes numbers `φ(s)` such that `LIS(B[l..r])` is the number of `s ∈ [l,r]` with `φ(s) > r`." In the program the first cell is number 0, so `[l,r]` is `l < s ≤ r+1`. -/
theorem phi_counts (a : RangeLIS.Arr) (l r : ℕ) (hr : r < a.length) (hlr : l ≤ r) :
    ((phi a).filter fun p => decide (l < p.1 ∧ p.1 ≤ r + 1) && decide (r + 1 < p.2)).length = rangeLis a l r := by
  have h := query_formula a (sKernel_inv a) l r
  dsimp only at h
  rw [show min (r + 1) a.length = r + 1 by omega] at h
  rw [← h]
  change _ = ((phi a).filter _).length - ((phi a).filter _).length
  have e := List.length_eq_length_filter_add (l := (phi a).filter fun p => decide (l < p.1) && decide (r + 1 < p.2)) fun p => decide (p.1 ≤ r + 1)
  rw [List.filter_filter, List.filter_filter] at e
  have e1 : (phi a).filter (fun p => decide (p.1 ≤ r + 1) && (decide (l < p.1) && decide (r + 1 < p.2))) =
      (phi a).filter fun p => decide (l < p.1 ∧ p.1 ≤ r + 1) && decide (r + 1 < p.2) := List.filter_congr fun p _ => by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
  have e2 : (phi a).filter (fun p => (!decide (p.1 ≤ r + 1)) && (decide (l < p.1) && decide (r + 1 < p.2))) =
      (phi a).filter fun p => decide (r + 1 < p.1) && decide (r + 1 < p.2) := List.filter_congr fun p _ => by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega
  rw [e1, e2] at e
  omega

/-- Example: `w = 3 1 4 2`, `B = 1 3 0 2` (from 0), and `T_w(1,4) = 2`. -/
example : ranksOf [3, 1, 4, 2] = [1, 3, 0, 2] := by decide

end RangeLIS.PaperText.Cube.Static
