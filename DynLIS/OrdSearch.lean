module

public import DynLIS.CostPrims
public import DynLIS.PBST

/-!
# Counted searches on `Ordnode ℤ`: results and costs

A part of a larger file of the development: only what the theorems and tests of this project use, `tset_left_sub`,
`tset_right_sub`, `mem_tset_node_self`, `size_eq_card_tset`, `rankC_fst_aux`, `rankC_fst`, `rankC_cost`.
-/

@[expose] public section

namespace DynLIS

open _root_.Ordnode

/-- Elements of a subtree are elements of the tree. -/
theorem tset_left_sub (s : ℕ) (l : Ordnode ℤ) (y : ℤ) (r : Ordnode ℤ) :
    tset l ⊆ tset (Ordnode.node s l y r) := by
  rw [tset_node]; exact Finset.subset_union_left

theorem tset_right_sub (s : ℕ) (l : Ordnode ℤ) (y : ℤ) (r : Ordnode ℤ) :
    tset r ⊆ tset (Ordnode.node s l y r) := by
  rw [tset_node]; exact (Finset.subset_insert _ _).trans Finset.subset_union_right

theorem mem_tset_node_self (s : ℕ) (l : Ordnode ℤ) (y : ℤ) (r : Ordnode ℤ) :
    y ∈ tset (Ordnode.node s l y r) := by
  rw [tset_node]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

/-- On a sized, ordered tree the stored size is the number of distinct elements. -/
theorem size_eq_card_tset : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ},
    Bounded t o₁ o₂ → Sized t → size t = (tset t).card
  | .nil, _, _, _, _ => rfl
  | .node s l y r, _, _, h, hs => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    have lt_l := all_iff_tset.1 h.1.mem_lt
    rw [hs.size_eq, size_eq_card_tset h.1 hs.2.1, size_eq_card_tset h.2 hs.2.2, tset_node,
      Finset.card_union_of_disjoint, Finset.card_insert_of_notMem fun hy => lt_irrefl y (gt_r y hy)]
    · omega
    · rw [Finset.disjoint_left]
      intro a ha ha'
      rcases Finset.mem_insert.1 ha' with rfl | ha'
      · exact lt_irrefl a (lt_l a ha)
      · exact lt_asymm (lt_l a ha) (gt_r a ha')

theorem rankC_fst_aux (u : ℤ) : ∀ {t : Ordnode ℤ} {o₁ : WithBot ℤ} {o₂ : WithTop ℤ},
    Bounded t o₁ o₂ → Sized t → (rankC u t).1 = ((tset t).filter (· ≤ u)).card
  | .nil, _, _, _, _ => rfl
  | .node s l y r, _, _, h, hs => by
    have gt_r := all_iff_tset.1 h.2.mem_gt
    have lt_l := all_iff_tset.1 h.1.mem_lt
    simp only [rankC]
    split_ifs with hyu
    · have hl : (tset l).filter (· ≤ u) = tset l :=
        Finset.filter_true_of_mem fun a ha => (lt_l a ha).le.trans hyu
      rw [rankC_fst_aux u h.2 hs.2.2, size_eq_card_tset h.1 hs.2.1, tset_node,
        Finset.filter_union, Finset.filter_insert, ite_eq_left hyu, hl, Finset.card_union_of_disjoint,
        Finset.card_insert_of_notMem fun hy => lt_irrefl y (gt_r y (Finset.mem_filter.1 hy).1)]
      · omega
      · rw [Finset.disjoint_left]
        intro a ha ha'
        rcases Finset.mem_insert.1 ha' with rfl | ha'
        · exact lt_irrefl a (lt_l a ha)
        · exact lt_asymm (lt_l a ha) (gt_r a (Finset.mem_filter.1 ha').1)
    · have hr : (tset r).filter (· ≤ u) = ∅ := Finset.filter_eq_empty_iff.2 fun a ha h' =>
        hyu ((gt_r a ha).le.trans h')
      rw [rankC_fst_aux u h.1 hs.2.1, tset_node, Finset.filter_union, Finset.filter_insert,
        ite_eq_right hyu, hr, Finset.union_empty]

theorem rankC_fst {t : Ordnode ℤ} (h : Valid t) (u : ℤ) :
    (rankC u t).1 = ((tset t).filter (· ≤ u)).card :=
  rankC_fst_aux u h.ord h.sz

theorem rankC_cost (u : ℤ) (t : Ordnode ℤ) : (rankC u t).2 ≤ hgt t + 1 := by
  induction t with
  | nil => simp [rankC, hgt]
  | node s l y r ihl ihr =>
    simp only [rankC, hgt]
    split_ifs <;> simp only <;> omega

end DynLIS
