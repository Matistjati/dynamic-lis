import RangeLIS.PaperText.ABridge
import RangeLIS.Corridor.FrozenKer
import RangeLIS.Corridor.Rate

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1, "Static range-LIS": `lem:static`

* `lem_static`: the lemma, with the library's structure (`Corridor.kerBuild`, `Corridor.kerAt`)
* `lem_static_ranks`: the reduction in the proof of the text, from a word to a subarray of the array of ranks
-/

namespace RangeLIS.PaperText

open Corridor (lg)

/-- "Recall that `L = ⌊log₂(n+2)⌋ + 1`." -/
def LL (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

theorem LL_eq (n : ℕ) : LL n = lg n := rfl

/-- A word with heights at most `n` has at most `n` heights. -/
theorem IsWord.length_le {w : List ℕ} (hw : IsWord w) {n : ℕ} (hn : ∀ h ∈ w, h ≤ n) : w.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hw.nodup]
  calc w.toFinset.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card fun h hh => by
        have := List.mem_toFinset.1 hh
        exact Finset.mem_Icc.2 ⟨hw.pos h this, hn h this⟩
    _ = n := by simp

/-- **`lem:static`** (Section "Static range-LIS"). "For a word `w` with `m` heights, all of them at most `n`, one can build in
`O((m+1)L²)` time a structure that returns `T_w(x,z)` for any `0 ≤ x ≤ z ≤ n` in `O(L)` time."

Difference: the constant is explicit (`300`), and a time is a number of steps of the library's cost model
(`RangeLIS/CostModel.lean`). Proved from `Corridor.kerAt_val`, `Corridor.kerBuild_cost`, `Corridor.kerAt_cost`. The program
is that of the text: the array of ranks, two binary searches, and a structure for static range-LIS (`lem_static_ranks`, `MStaticT0.lean`).
This structure is our own and not the cited one, with the same bounds: divide and conquer over the values, and a wavelet tree. -/
theorem lem_static (w : List ℕ) (hw : IsWord w) (n : ℕ) (hn : ∀ h ∈ w, h ≤ n) :
    (Corridor.kerBuild w).cost ≤ 300 * (w.length + 1) * LL n ^ 2 ∧
    ∀ x z, x ≤ z → z ≤ n → (Corridor.kerAt (Corridor.kerBuild w).val x z).val = transfer w x z ∧
      (Corridor.kerAt (Corridor.kerBuild w).val x z).cost ≤ 300 * LL n := by
  have hl : lg w.length ≤ LL n := Corridor.lg_mono (hw.length_le hn)
  refine ⟨(Corridor.kerBuild_cost w).trans ?_, fun x z _ _ => ⟨?_, (Corridor.kerAt_cost w x z).trans ?_⟩⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)
  · rw [Corridor.kerAt_val, transfer_eq_T]
  · exact Nat.mul_le_mul_left _ hl

/-- "If the heights are at most `Y` instead of `n`, the same holds with `log₂(Y+2)` in place of `L`." (With the real logarithm; the
constants double or quadruple, as `⌊log₂(Y+2)⌋ + 1 ≤ 2 log₂(Y+2)`.) -/
theorem lem_static_Y (w : List ℕ) (hw : IsWord w) (Y : ℕ) (hY : ∀ h ∈ w, h ≤ Y) :
    ((Corridor.kerBuild w).cost : ℝ) ≤ 1200 * (w.length + 1) * Real.logb 2 (Y + 2) ^ 2 ∧
    ∀ x z, x ≤ z → z ≤ Y → (Corridor.kerAt (Corridor.kerBuild w).val x z).val = transfer w x z ∧
      ((Corridor.kerAt (Corridor.kerBuild w).val x z).cost : ℝ) ≤ 600 * Real.logb 2 (Y + 2) := by
  obtain ⟨h1, h2⟩ := lem_static w hw Y hY
  have hl : (LL Y : ℝ) ≤ 2 * Real.logb 2 (Y + 2) := by
    have a1 : ((Nat.log 2 (Y + 2) : ℕ) : ℝ) ≤ Real.logb 2 (Y + 2) := by
      have := Real.natLog_le_logb (Y + 2) 2
      exact_mod_cast this
    have a2 : (1 : ℝ) ≤ Real.logb 2 (Y + 2) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
      have : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
      linarith
    unfold LL; push_cast; linarith
  have h0 : (0 : ℝ) ≤ LL Y := Nat.cast_nonneg _
  refine ⟨?_, fun x z hx hz => ⟨(h2 x z hx hz).1, ?_⟩⟩
  · have h1' : ((Corridor.kerBuild w).cost : ℝ) ≤ 300 * (w.length + 1) * (LL Y : ℝ) ^ 2 := by exact_mod_cast h1
    calc _ ≤ _ := h1'
      _ ≤ 300 * (w.length + 1) * (2 * Real.logb 2 (Y + 2)) ^ 2 := by gcongr
      _ = _ := by ring
  · have h2' : ((Corridor.kerAt (Corridor.kerBuild w).val x z).cost : ℝ) ≤ 300 * (LL Y : ℝ) := by exact_mod_cast (h2 x z hx hz).2
    linarith

/-! ### The proof of the text: ranks -/

/-- The length of a longest increasing subsequence of a list of numbers. -/
noncomputable def lisOf (l : List ℕ) : ℕ := sSup {m | ∃ s : List ℕ, s.Sublist l ∧ s.Pairwise (· < ·) ∧ s.length = m}

theorem lisOf_isGreatest (l : List ℕ) :
    IsGreatest {m | ∃ s : List ℕ, s.Sublist l ∧ s.Pairwise (· < ·) ∧ s.length = m} (lisOf l) := by
  have hb : BddAbove {m | ∃ s : List ℕ, s.Sublist l ∧ s.Pairwise (· < ·) ∧ s.length = m} :=
    ⟨l.length, by rintro m ⟨s, hs, -, rfl⟩; exact hs.length_le⟩
  exact ⟨Nat.sSup_mem ⟨0, [], List.nil_sublist _, List.Pairwise.nil, rfl⟩ hb, fun m hm => le_csSup hb hm⟩

/-- "Replace the heights by their ranks `1,…,m`, and let `B[i]` be the index in `w` of the height with rank `i`": `B` lists all
indices, in the order of their heights. (Ranks and indices count from `0` here.) -/
structure IsRankArray (w B : List ℕ) : Prop where
  perm : B.Perm (List.range w.length)
  sorted : B.Pairwise fun a b => w.getD a 0 < w.getD b 0

theorem map_getD_range (w : List ℕ) : (List.range w.length).map (fun i => w.getD i 0) = w := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

/-- In a list in which `p` holds for a first part only, this part has as many elements as `p` holds for. -/
theorem take_countP {α : Type*} (p : α → Bool) : ∀ l : List α, l.Pairwise (fun a b => p b = true → p a = true) →
    l.take (l.countP p) = l.filter p ∧ l.drop (l.countP p) = l.filter fun a => !p a
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨h3, h4⟩ := take_countP p l h2
    by_cases ha : p a = true
    · rw [List.countP_cons_of_pos ha, List.filter_cons_of_pos ha, List.take_succ_cons, List.drop_succ_cons, h3, h4,
        List.filter_cons_of_neg (by simp [ha])]
      exact ⟨rfl, rfl⟩
    · have h5 : ∀ b ∈ l, p b = false := fun b hb => by
        by_contra hb'
        exact ha (h1 b hb (by simpa using hb'))
      have h6 : l.countP p = 0 := List.countP_eq_zero.2 fun b hb => by simp [h5 b hb]
      have h7 : (a :: l).countP p = 0 := by rw [List.countP_cons_of_neg ha, h6]
      rw [h7, List.filter_eq_nil_iff.2 (by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ha
        · simp [h5 b hb]), List.filter_eq_self.2 (by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · simp [ha]
        · simp [h5 b hb])]
      exact ⟨rfl, rfl⟩

/-- A part of a strictly sorted list that is strictly sorted itself is a sublist. -/
theorem sublist_of_sorted {α : Type*} (r : α → α → Prop) (hr : ∀ a, ¬ r a a) (hr' : ∀ a b, r a b → ¬ r b a)
    {s l : List α} (hs : s.Pairwise r) (hl : l.Pairwise r) (h : ∀ a ∈ s, a ∈ l) : s.Sublist l := by
  classical
  have : Std.Irrefl r := ⟨hr⟩
  have : Std.Antisymm r := ⟨fun a b h₁ h₂ => absurd h₂ (hr' a b h₁)⟩
  have e : s = l.filter (· ∈ s) := List.Pairwise.eq_of_mem_iff hs (hl.filter _) fun a => by
    rw [List.mem_filter]
    exact ⟨fun h' => ⟨h a h', by simpa using h'⟩, fun h' => by simpa using h'.2⟩
  rw [e]; exact List.filter_sublist

/-- The subarray of the ranks that belong to heights in `(x,z]`; its ends are two counts, "Two binary searches find the ends of
this subarray". -/
theorem subarray_eq (w B : List ℕ) (hB : IsRankArray w B) (x z : ℕ) (hxz : x ≤ z) :
    (B.take (w.countP (· ≤ z))).drop (w.countP (· ≤ x)) = B.filter fun i => decide (x < w.getD i 0 ∧ w.getD i 0 ≤ z) := by
  have hcount : ∀ y, w.countP (· ≤ y) = B.countP fun i => decide (w.getD i 0 ≤ y) := fun y => by
    conv_lhs => rw [← map_getD_range w]
    rw [List.countP_map, ← hB.perm.countP_eq]; rfl
  have hp : ∀ y, B.Pairwise fun a b => decide (w.getD b 0 ≤ y) = true → decide (w.getD a 0 ≤ y) = true := fun y =>
    hB.sorted.imp fun {a b} h h' => by simp only [decide_eq_true_eq] at h' ⊢; omega
  have h1 := (take_countP (fun i => decide (w.getD i 0 ≤ z)) B (hp z)).1
  have h2 := (take_countP (fun i => decide (w.getD i 0 ≤ x)) (B.filter fun i => decide (w.getD i 0 ≤ z)) ((hp x).filter _)).2
  have h3 : (B.filter fun i => decide (w.getD i 0 ≤ z)).countP (fun i => decide (w.getD i 0 ≤ x)) =
      B.countP fun i => decide (w.getD i 0 ≤ x) := by
    rw [List.countP_filter]
    refine List.countP_congr fun i _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [hcount z, h1, hcount x, ← h3, h2, List.filter_filter]
  refine List.filter_congr fun i _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega

/-- **The proof of `lem:static`.** "An increasing subsequence of `w` with heights in `(x,z]` is an increasing subsequence of the
subarray of `B` whose ranks belong to heights in `(x,z]`." So `T_w(x,z)` is the LIS of a subarray of `B`. Difference: none. -/
theorem lem_static_ranks (w : List ℕ) (hw : IsWord w) (B : List ℕ) (hB : IsRankArray w B) (x z : ℕ) (hxz : x ≤ z) :
    transfer w x z = lisOf ((B.take (w.countP (· ≤ z))).drop (w.countP (· ≤ x))) := by
  rw [subarray_eq w B hB x z hxz]
  apply le_antisymm
  · obtain ⟨s, hs, hl⟩ := exists_incSub w x z
    rw [← hl]
    have h1 := hs.sub
    rw [← map_getD_range w] at h1
    obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 h1
    refine (lisOf_isGreatest _).2 ⟨t, ?_, List.pairwise_lt_range.sublist ht, by simp⟩
    refine sublist_of_sorted (fun a b => w.getD a 0 < w.getD b 0) (fun _ => lt_irrefl _) (fun _ _ => lt_asymm)
      (List.pairwise_map.1 hs.inc) (hB.sorted.filter _) fun a ha => ?_
    exact List.mem_filter.2 ⟨hB.perm.mem_iff.2 (ht.subset ha), by simpa using hs.win _ (List.mem_map_of_mem ha)⟩
  · obtain ⟨t, ht, hi, hl⟩ := (lisOf_isGreatest (B.filter fun i => decide (x < w.getD i 0 ∧ w.getD i 0 ≤ z))).1
    rw [← hl]
    have h1 : t.Sublist (List.range w.length) :=
      sublist_of_sorted (· < ·) (fun _ => lt_irrefl _) (fun _ _ => lt_asymm) hi List.pairwise_lt_range fun a ha =>
        hB.perm.mem_iff.1 (List.mem_of_mem_filter (ht.subset ha))
    have h2 := h1.map fun i => w.getD i 0
    rw [map_getD_range] at h2
    have := IncSub.length_le (w := w) (x := x) (z := z) (s := t.map fun i => w.getD i 0) ⟨h2,
      List.pairwise_map.2 ((hB.sorted.filter _).sublist ht), fun h hh => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
        simpa using (List.mem_filter.1 (ht.subset hi)).2⟩
    simpa using this

/-- Example: `w = 3 1 4 2` has the array of ranks `B = 1 3 0 2` (from `0`). -/
example : IsRankArray [3, 1, 4, 2] [1, 3, 0, 2] := ⟨by decide, by decide⟩

end RangeLIS.PaperText
