import RangeLIS.PaperText.CRun
import DynLIS.Basic

/-! # The array of the text and the list of the library

The library numbers the positions from 0 and takes a list of length `n`; the text numbers them from 1. `lis_toList`: the two brute-force lengths agree. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

/-- The array `A[1..n]` as a list. -/
def toList (n : ℕ) (A : Arr) : List (Option ℤ) := (List.range n).map fun i => A (i+1)

theorem length_toList (n : ℕ) (A : Arr) : (toList n A).length = n := by simp [toList]

theorem mem_toList {n : ℕ} {A : Arr} {y : Option ℤ} (h : y ∈ toList n A) : ∃ i, 1 ≤ i ∧ i ≤ n ∧ A i = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h; exact ⟨i+1, by omega, by have := List.mem_range.1 hi; omega, rfl⟩

theorem toList_update {n : ℕ} {A : Arr} {x : ℕ} (hx : 1 ≤ x) (y : ℤ) :
    toList n (Function.update A x (some y)) = DynLIS.assign (toList n A) (x-1) y := by
  unfold toList DynLIS.assign
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_set]
  split_ifs with h
  · rw [show i + 1 = x by omega, Function.update_self]
  · rw [Function.update_of_ne (by omega), List.getElem_map, List.getElem_range]

theorem lis_toList (n : ℕ) (A : Arr) : DynLIS.lis (DynLIS.vals (toList n A)) = lisArr n A := by
  classical
  have e : DynLIS.vals (toList n A) = (List.range n).filterMap fun i => A (i+1) := by
    unfold DynLIS.vals toList; rw [List.filterMap_map]; rfl
  rw [e]
  apply le_antisymm
  · obtain ⟨s, hs, hp, hl⟩ := DynLIS.exists_lis ((List.range n).filterMap fun i => A (i+1))
    rw [← hl]
    obtain ⟨r, hr, rfl⟩ := List.sublist_filterMap_iff.1 hs
    have hr0 : r.Pairwise (· < ·) := List.Pairwise.sublist hr List.pairwise_lt_range
    let r' := r.filter fun i => (A (i+1)).isSome
    have hr' : r'.Pairwise (· < ·) := List.Pairwise.sublist List.filter_sublist hr0
    have h1 : ((r.filterMap fun i => A (i+1))).length = r'.length := by
      rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter]
    have hnd : r'.Nodup := hr'.imp fun h => ne_of_lt h
    have hc : #(r'.toFinset.image (· + 1)) = r'.length := by
      rw [card_image_of_injective _ (add_left_injective 1), List.toFinset_card_of_nodup hnd]
    rw [h1, ← hc]
    have hmem : ∀ i, i ∈ r' ↔ i ∈ r ∧ (A (i+1)).isSome := fun i => List.mem_filter
    rw [List.pairwise_filterMap] at hp
    refine Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_⟩)
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hi
      have := List.mem_range.1 (hr.subset ((hmem b).1 (List.mem_toFinset.1 hb)).1)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hi; exact ((hmem b).1 (List.mem_toFinset.1 hb)).2
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hi; obtain ⟨b, hb, rfl⟩ := mem_image.1 hj
      have ha' := (hmem a).1 (List.mem_toFinset.1 ha); have hb' := (hmem b).1 (List.mem_toFinset.1 hb)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ha'.2; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hb'.2
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha'.1; obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hb'.1
      have h2 : i < j := by
        by_contra h3
        rcases (not_lt.1 h3).eq_or_lt with h4 | h4
        · subst h4; omega
        · have := List.pairwise_iff_getElem.1 hr0 j i hj' hi' h4; omega
      have h3 := List.pairwise_iff_getElem.1 hp i j hi' hj' h2 u hu v hv
      rw [hu, hv]; exact h3
  · unfold lisArr
    refine Finset.sup_le fun I hI => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hI
    have hI' : ∀ i ∈ I, 1 ≤ i ∧ i ≤ n := fun i hi => mem_Icc.1 (mem_powerset.1 h1 hi)
    let r := (List.range n).filter fun i => decide (i + 1 ∈ I)
    have hr : ∀ i, i ∈ r ↔ i < n ∧ i + 1 ∈ I := fun i => by simp [r]
    have hr0 : r.Pairwise (· < ·) := List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range
    have hnd : r.Nodup := hr0.imp fun h => ne_of_lt h
    have hl : (r.filterMap fun i => A (i+1)).length = #I := by
      rw [List.length_filterMap_eq_countP, List.countP_eq_length.2 fun i hi => h2 _ ((hr i).1 hi).2, ← List.toFinset_card_of_nodup hnd]
      refine card_bij (fun i _ => i + 1) (fun i hi => ((hr i).1 (List.mem_toFinset.1 hi)).2) (fun a _ b _ h => by omega) fun i hi => ?_
      have := hI' i hi
      exact ⟨i-1, List.mem_toFinset.2 ((hr _).2 ⟨by omega, by rw [Nat.sub_add_cancel this.1]; exact hi⟩), by omega⟩
    rw [← hl]
    refine DynLIS.le_lis (List.Sublist.filterMap _ List.filter_sublist) (List.pairwise_filterMap.2 ?_)
    refine hr0.imp_of_mem fun {a b} ha hb hab u hu v hv => ?_
    have := h3 _ ((hr a).1 ha).2 _ ((hr b).1 hb).2 (by omega)
    rw [hu, hv] at this; exact this

end RangeLIS.PaperText.Cube
