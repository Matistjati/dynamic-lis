import RangeLIS.PaperText.ETermsTime

/-!
# The entries of patience sorting (a section of an earlier version of the text, proof of `lem:terms` (d), and the paragraph *Layers*)

"For each length `ℓ` we keep the least slot `c_ℓ` in which a chain of `ℓ` of the points that were read can end."

`L` are the slots of the points that were read, in the order in which they were read, so by increasing height. A chain is then an increasing subsequence of `L`. For the layers `L` are the heights of the points that were
read, by increasing slots. The entries are the set `patience L`; the program has them in the search tree `t` with `Tails t L`. The number `ℓ` of an entry `c` is `entryNo L c`, the number of entries that are at most `c`.

* `entry_least`: the entry with the number `ℓ` is `c_ℓ`.
* `entries_len`: "there are as many of these entries as a longest chain has points".
* `new_ends`: the new point "is the end of a chain of `ℓ` points if and only if `ℓ = 1` or `c_{ℓ-1} < j`".
* `entries_new`: "`j` replaces the least entry that is greater than `j`, or it becomes a new last entry if there is none".
* `pass_tree`: the program keeps exactly these entries, and a point takes `O(log n)` steps.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open DynLIS (patience lis le_lis exists_lis)
open DynLIS.CubeOuter.O2 (push Tails tails_nil)
open Finset

variable {L : List ℤ} {c u z : ℤ} {ℓ : ℕ}

/-- a chain of `ℓ` of the numbers that were read can end in `c` -/
def CanEnd (L : List ℤ) (ℓ : ℕ) (c : ℤ) : Prop := ∃ s : List ℤ, (s ++ [c]).Sublist L ∧ (s ++ [c]).Pairwise (· < ·) ∧ s.length + 1 = ℓ

/-- the number of the entries that are at most `u`; for an entry this is its number `ℓ` -/
def entryNo (L : List ℤ) (u : ℤ) : ℕ := ((patience L).filter (· ≤ u)).card

theorem entryNo_eq (L : List ℤ) (u : ℤ) : entryNo L u = lis (L.filter (· ≤ u)) := (DynLIS.profile_eq_card_patience L u).symm

/-- the entries below an entry have smaller numbers -/
theorem entryNo_lt (hc : c ∈ patience L) (h : u < c) : entryNo L u < entryNo L c := by
  refine card_lt_card ⟨fun t ht => ?_, fun hs => ?_⟩
  · have := mem_filter.1 ht
    exact mem_filter.2 ⟨this.1, this.2.trans h.le⟩
  · have := (mem_filter.1 (hs (mem_filter.2 ⟨hc, le_rfl⟩))).2
    omega

theorem entryNo_pos (hc : c ∈ patience L) : 1 ≤ entryNo L c := card_pos.2 ⟨c, mem_filter.2 ⟨hc, le_rfl⟩⟩

/-- a chain that ends in `c` is counted there -/
theorem CanEnd.entryNo (h : CanEnd L ℓ c) : ℓ ≤ entryNo L c := by
  obtain ⟨s, h1, h2, rfl⟩ := h
  rw [entryNo_eq]
  have all : ∀ x ∈ s ++ [c], x ≤ c := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact ((List.pairwise_append.1 h2).2.2 x hx c (by simp)).le
    · exact (List.mem_singleton.1 hx).le
  have h3 := h1.filter fun x => decide (x ≤ c)
  rw [List.filter_eq_self.2 fun x hx => decide_eq_true (all x hx)] at h3
  simpa using le_lis h3 h2

/-- a longest chain among the numbers up to `u` ends at some `d ≤ u` -/
theorem exists_end (h : 1 ≤ entryNo L u) : ∃ d ≤ u, CanEnd L (entryNo L u) d := by
  obtain ⟨s, h1, h2, h3⟩ := exists_lis (L.filter (· ≤ u))
  rw [← entryNo_eq] at h3
  rcases List.eq_nil_or_concat' s with rfl | ⟨s, d, rfl⟩
  · simp at h3; omega
  · have : d ∈ L.filter (· ≤ u) := h1.subset (by simp)
    exact ⟨d, by simpa using (List.mem_filter.1 this).2, s, h1.trans List.filter_sublist, h2, by simpa using h3⟩

/-- **"the least slot `c_ℓ` in which a chain of `ℓ` of the points that were read can end"** -/
theorem entry_least (hc : c ∈ patience L) : IsLeast {d | CanEnd L (entryNo L c) d} c := by
  have low : ∀ d, CanEnd L (entryNo L c) d → c ≤ d := fun d hd => by
    by_contra n
    exact absurd hd.entryNo (not_le.2 (entryNo_lt hc (not_le.1 n)))
  obtain ⟨d, h1, h2⟩ := exists_end (entryNo_pos hc)
  obtain rfl : d = c := le_antisymm h1 (low d h2)
  exact ⟨h2, low⟩

/-- **"there are as many of these entries as a longest chain has points"** -/
theorem entries_len (L : List ℤ) : (patience L).card = lis L := (DynLIS.lis_eq_card_patience L).symm

/-- every number up to the greatest one is the number of an entry -/
theorem exists_entry (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ entryNo L u) : ∃ c ∈ patience L, c ≤ u ∧ entryNo L c = ℓ := by
  set A := (patience L).filter fun t => ℓ ≤ entryNo L t
  have ne : ((patience L).filter (· ≤ u)).Nonempty := card_pos.1 (h1.trans h2)
  have same : entryNo L (((patience L).filter (· ≤ u)).max' ne) = entryNo L u := by
    refine congrArg card (filter_congr fun t ht => ⟨fun h => h.trans (mem_filter.1 (max'_mem _ ne)).2, fun h => le_max' _ _ (mem_filter.2 ⟨ht, h⟩)⟩)
  have hm := mem_filter.1 (max'_mem _ ne)
  have hA : A.Nonempty := ⟨_, mem_filter.2 ⟨hm.1, by rw [same]; exact h2⟩⟩
  have hc := mem_filter.1 (min'_mem A hA)
  refine ⟨A.min' hA, hc.1, (min'_le A _ (mem_filter.2 ⟨hm.1, by rw [same]; exact h2⟩)).trans hm.2, le_antisymm ?_ hc.2⟩
  by_contra n
  -- the entries before it are at least `ℓ`, and the last of them would be in `A`
  have split : entryNo L (A.min' hA) ≤ entryNo L (A.min' hA - 1) + 1 := by
    unfold entryNo
    rw [show (patience L).filter (· ≤ A.min' hA) = insert (A.min' hA) ((patience L).filter (· ≤ A.min' hA - 1)) from ?_]
    · exact card_insert_le _ _
    · ext t
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨a, b⟩
        rcases eq_or_lt_of_le b with e | e
        · exact Or.inl e
        · exact Or.inr ⟨a, by omega⟩
      · rintro (e | ⟨a, b⟩)
        · rw [e]; exact ⟨hc.1, le_rfl⟩
        · exact ⟨a, by omega⟩
  have big : ℓ ≤ entryNo L (A.min' hA - 1) := by omega
  have ne' : ((patience L).filter (· ≤ A.min' hA - 1)).Nonempty := card_pos.1 (h1.trans big)
  have hm' := mem_filter.1 (max'_mem _ ne')
  have same' : entryNo L (((patience L).filter (· ≤ A.min' hA - 1)).max' ne') = entryNo L (A.min' hA - 1) :=
    congrArg card (filter_congr fun t ht => ⟨fun h => h.trans hm'.2, fun h => le_max' _ _ (mem_filter.2 ⟨ht, h⟩)⟩)
  have := min'_le A _ (mem_filter.2 ⟨hm'.1, by rw [same']; exact big⟩)
  have := hm'.2
  omega

/-- **The next point**, with the number `z`: "it is the end of a chain of `ℓ` points if and only if `ℓ = 1` or `c_{ℓ-1} < j`". -/
theorem new_ends (h : 1 ≤ ℓ) : (∃ s : List ℤ, s.Sublist L ∧ (s ++ [z]).Pairwise (· < ·) ∧ s.length + 1 = ℓ) ↔ ℓ = 1 ∨ ∃ c ∈ patience L, entryNo L c = ℓ - 1 ∧ c < z := by
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    rcases List.eq_nil_or_concat' s with rfl | ⟨s, d, rfl⟩
    · exact Or.inl (by simpa using h3.symm)
    · obtain ⟨a1, -, a3⟩ := List.pairwise_append.1 h2
      have e : CanEnd L (ℓ - 1) d := ⟨s, h1, a1, by simp at h3; omega⟩
      obtain ⟨c, c1, c2, c3⟩ := exists_entry (by simp at h3; omega) e.entryNo
      exact Or.inr ⟨c, c1, c3, c2.trans_lt (a3 d (by simp) z (by simp))⟩
  · rintro (rfl | ⟨c, c1, c2, c3⟩)
    · exact ⟨[], List.nil_sublist _, List.pairwise_singleton _ _, rfl⟩
    · obtain ⟨s, h1, h2, h3⟩ := (entry_least c1).1
      refine ⟨s ++ [c], h1, List.pairwise_append.2 ⟨h2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩, by simp; omega⟩
      rw [List.mem_singleton.1 hy]
      rcases List.mem_append.1 hx with hx | hx
      · exact ((List.pairwise_append.1 h2).2.2 x hx c (by simp)).trans c3
      · rw [List.mem_singleton.1 hx]; exact c3

/-- **"only one entry changes: `j` replaces the least entry that is greater than `j`, or it becomes a new last entry if there is none"** -/
theorem entries_new (hz : z ∉ L) : patience (L ++ [z]) =
    if h : ((patience L).filter (z < ·)).Nonempty then insert z ((patience L).erase (((patience L).filter (z < ·)).min' h)) else insert z (patience L) := by
  have e : (patience L).filter (z ≤ ·) = (patience L).filter (z < ·) := filter_congr fun t ht =>
    ⟨fun h => lt_of_le_of_ne h fun e => hz (e ▸ DynLIS.mem_of_mem_patience ht), le_of_lt⟩
  rw [DynLIS.patience_append_singleton, DynLIS.phi, DynLIS.succ, e]
  split_ifs with h
  · rw [← coe_min' h]
    congr 1
    ext t
    simp only [mem_filter, mem_erase, ne_eq, WithTop.coe_inj]
    tauto
  · rw [not_nonempty_iff_eq_empty.1 h, min_empty]
    congr 1
    exact filter_true_of_mem fun t _ => WithTop.coe_ne_top

/-- the tree of the program after the numbers of `L` -/
def treeOf (L : List ℤ) : Ordnode ℤ := L.foldl (fun t z => (push z t).val) .nil

/-- **"In a search tree this takes `O(log n)` time."** The tree has exactly the entries, its size is read in one step, and a point takes at most `20 lg N` steps if at most `N` points are read. -/
theorem pass_tree (L : List ℤ) : Tails (treeOf L) L ∧ Ordnode.size (treeOf L) = lis L ∧ ∀ (N : ℕ) (z : ℤ), L.length ≤ N → treeOf (L ++ [z]) = (push z (treeOf L)).val ∧ (push z (treeOf L)).cost ≤ 20 * DynLIS.CubeOuter.lg N := by
  have h : Tails (treeOf L) L := by
    induction L using List.reverseRecOn with
    | nil => exact tails_nil
    | append_singleton L z ih => rw [treeOf, List.foldl_append]; exact ih.push z
  exact ⟨h, h.size, fun N z hN => ⟨by rw [treeOf, List.foldl_append]; rfl, h.push_cost hN z⟩⟩

end RangeLIS.PaperText.Below
