import RangeLIS.PaperText.ABuild

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 12 of paper 1, "The tree": the groups

"We group the leaves from left to right into groups of `K`, the last of which may be smaller, and make a node for each group. We do the same with
the new nodes, and so on, until at most `K` nodes are left." `build_shape`: in the tree that `Corridor.Alg.buildK` makes, level `i` has
`levelSize K (2m+1) i` nodes, and on every level `1, …, J` all nodes have exactly `K` children, except the last one.
-/

namespace RangeLIS.PaperText

open Corridor (lg)
open Corridor.Alg Corridor.Alg.V7

/-- The number of nodes on level `i` in the tree with the body `b` of height `j` (its own node counts). -/
def nodesAt : (j : ℕ) → Body j → ℕ → ℕ
  | 0, _, i => if i = 0 then 1 else 0
  | j + 1, l, i => if i = j + 1 then 1 else ((show List (Blk j) from l).map fun b => nodesAt j b.body i).sum

/-- The numbers of children of the nodes on level `i`, from left to right. -/
def kidsAt : (j : ℕ) → Body j → ℕ → List ℕ
  | 0, _, _ => []
  | j + 1, l, i => if i = j + 1 then [(show List (Blk j) from l).length] else (show List (Blk j) from l).flatMap fun b => kidsAt j b.body i

theorem nodesAt_self : ∀ (j : ℕ) (b : Body j), nodesAt j b j = 1
  | 0, _ => rfl
  | j + 1, b => by simp only [nodesAt, ite_true]

/-- "groups of `K`, the last of which may be smaller": the sizes of the groups of a non-empty list. -/
theorem chunks_sizes {α : Type} {K : ℕ} (hK : 1 ≤ K) : ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel → 1 ≤ l.length →
    ∃ r, 1 ≤ r ∧ r ≤ K ∧ (chunks K fuel l).val.map List.length = List.replicate (W8.up K l.length - 1) K ++ [r]
  | 0, l, h, h1 => by omega
  | fuel + 1, [], _, h1 => absurd h1 (by simp)
  | fuel + 1, x :: l, h, _ => by
    rw [W8.val_chunks_cons, List.map_cons]
    have hu := W8.up_sub (m := (x :: l).length) hK (by simp)
    rcases Nat.lt_or_ge K (x :: l).length with c | c
    · obtain ⟨r, h1, h2, h3⟩ := chunks_sizes hK fuel ((x :: l).drop K) (by rw [List.length_drop]; simp only [List.length_cons] at *; omega)
        (by rw [List.length_drop]; omega)
      refine ⟨r, h1, h2, ?_⟩
      rw [h3, List.length_take_of_le c.le, List.length_drop, ← hu]
      have h4 : 1 ≤ W8.up K ((x :: l).length - K) := by
        rw [W8.up, Nat.one_le_div_iff (by omega)]; omega
      obtain ⟨u, hu'⟩ := Nat.exists_eq_add_of_le' h4
      rw [hu', Nat.add_sub_cancel, Nat.add_sub_cancel, List.replicate_succ, List.cons_append]
    · refine ⟨(x :: l).length, by simp, c, ?_⟩
      have h3 : (chunks K fuel ((x :: l).drop K)).val = [] := by
        rw [List.drop_eq_nil_of_le c]; cases fuel <;> rfl
      have h4 : W8.up K (x :: l).length = 1 := by
        rw [← hu, show (x :: l).length - K = 0 by omega, W8.up, Nat.div_eq_of_lt (by omega)]
      rw [h3, h4, List.take_of_length_le c]; rfl

/-- The node that is made for the group `c`. -/
def nodeOf (n j : ℕ) (c : List (Pre (Body j))) : Pre (Body (j + 1)) := (nodePre n c).val

/-- The children of a new node are the grouped nodes. -/
theorem nodePre_kids (n j : ℕ) (c : List (Pre (Body j))) (i : ℕ) (hi : i ≤ j) :
    nodesAt (j + 1) (nodeOf n j c).body i = (c.map fun b => nodesAt j b.body i).sum ∧
    kidsAt (j + 1) (nodeOf n j c).body i = c.flatMap (fun b => kidsAt j b.body i) ∧
    kidsAt (j + 1) (nodeOf n j c).body (j + 1) = [c.length] := by
  have e : ((sealKids n c []).val.list).map Block.body = c.map Pre.body := W8.sealKids_body n c []
  have hne : i ≠ j + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · change (if i = j + 1 then 1 else (((sealKids n c []).val.list).map fun b => nodesAt j b.body i).sum) = _
    rw [ite_eq_right hne]
    have := congrArg (fun l => (List.map (fun b => nodesAt j b i) l).sum) e
    simpa only [List.map_map, Function.comp_def] using this
  · change (if i = j + 1 then _ else ((sealKids n c []).val.list).flatMap fun b => kidsAt j b.body i) = _
    rw [ite_eq_right hne]
    have := congrArg (fun l => List.flatMap (fun b => kidsAt j b i) l) e
    simpa only [List.flatMap_map] using this
  · change (if j + 1 = j + 1 then [((sealKids n c []).val.list).length] else _) = _
    rw [ite_eq_left rfl, ← List.length_map (f := Block.body), e, List.length_map]

/-- One level after the other. -/
theorem level_shape {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (l : List (Pre LeafBody)) (hl : 1 ≤ l.length) : ∀ j,
    (∀ i ≤ j, ((level n K j l).val.map fun b => nodesAt j b.body i).sum = levelSize K l.length i) ∧
    ∀ i, 1 ≤ i → i ≤ j → ∃ r, 1 ≤ r ∧ r ≤ K ∧
      (level n K j l).val.flatMap (fun b => kidsAt j b.body i) = List.replicate (levelSize K l.length i - 1) K ++ [r]
  | 0 => by
    refine ⟨fun i hi => ?_, fun i h1 h2 => by omega⟩
    obtain rfl : i = 0 := by omega
    change (l.map fun b => 1).sum = l.length
    simp
  | j + 1 => by
    obtain ⟨h1, h2⟩ := level_shape hK n l hl j
    have hf : (W8.cutL n K j l).flatten = (level n K j l).val := (chunks_spec hK _ _ le_rfl).1
    have hs : (level n K (j + 1) l).val = (W8.cutL n K j l).map (nodeOf n j) := W8.val_level_succ n K j l
    have hlen : ∀ j, (level n K j l).val.length = levelSize K l.length j := fun j => by rw [W8.length_level hK, levelSize_eq]
    have hpos := (levelSize_lt hK hl j).1
    refine ⟨fun i hi => ?_, fun i h3 h4 => ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · simp only [nodesAt_self]
        rw [← hlen]; simp
      · rw [hs, ← h1 i (by omega), ← hf, List.map_map, List.map_flatten, List.sum_flatten, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun c _ => (nodePre_kids n j c i (by omega)).1)
    · rcases Nat.eq_or_lt_of_le h4 with rfl | h4
      · obtain ⟨r, r1, r2, r3⟩ := chunks_sizes hK (level n K j l).val.length (level n K j l).val le_rfl (by rw [hlen]; exact hpos)
        refine ⟨r, r1, r2, ?_⟩
        rw [hs, List.flatMap_map]
        have : ∀ c : List (Pre (Body j)), kidsAt (j + 1) (nodeOf n j c).body (j + 1) = [c.length] := fun c => (nodePre_kids n j c j le_rfl).2.2
        simp only [this]
        rw [show W8.up K (level n K j l).val.length = levelSize K l.length (j + 1) by rw [hlen]; rfl] at r3
        rw [← r3, W8.cutL]
        exact (List.map_eq_flatMap ..).symm
      · obtain ⟨r, r1, r2, r3⟩ := h2 i h3 (by omega)
        refine ⟨r, r1, r2, ?_⟩
        rw [← r3, hs, List.flatMap_map, ← hf, List.flatten_eq_flatMap, List.flatMap_assoc]
        exact List.flatMap_congr fun c _ => (nodePre_kids n j c i (by omega)).2.1

/-- **The groups of Section "The tree"**, in the tree `S` that the library builds for an array with `m` cells. "We group the leaves from left to
right into groups of `K`, the last of which may be smaller, and make a node for each group. We do the same with the new nodes, and so on, until at
most `K` nodes are left. These become the children of the root." So for every level `i ≤ J` there are `levelSize K (2m+1) i` nodes, for `1 ≤ i ≤ J`
the numbers of children from left to right are `K, …, K, r` with `1 ≤ r ≤ K`, and the root has all nodes of level `J` as children.
Difference: none. -/
theorem build_shape (K : ℕ) (hK : 2 ≤ K) (a : RangeLIS.Arr) :
    let S := (buildK K a).val
    let N := 2 * (srt a).length + 1
    (∀ i ≤ S.j, nodesAt (S.j + 1) S.root.body i = levelSize K N i) ∧
    (∀ i, 1 ≤ i → i ≤ S.j → ∃ r, 1 ≤ r ∧ r ≤ K ∧ kidsAt (S.j + 1) S.root.body i = List.replicate (levelSize K N i - 1) K ++ [r]) ∧
    kidsAt (S.j + 1) S.root.body (S.j + 1) = [levelSize K N S.j] := by
  have hm : (cellPts a.toArray 0 a.toArray.size).val.length = (srt a).length := by
    have e : (cellPts a.toArray 0 a.length).val = pts a 0 (a.length - 1) := by rw [cellPts_val, cellList_all]
    have e' : (srt a).Perm (pts a 0 (a.length - 1)) := List.perm_insertionSort _ _
    exact (congrArg List.length e).trans e'.length_eq.symm
  have key : ∀ (n m j : ℕ) (ps : List RangeLIS.Pt), ps.length = m →
      (∀ i ≤ j, nodesAt (j + 1) (nodeOf n j (level n K j (leaves n ps).val).val).body i = levelSize K (2 * m + 1) i) ∧
      (∀ i, 1 ≤ i → i ≤ j → ∃ r, 1 ≤ r ∧ r ≤ K ∧ kidsAt (j + 1) (nodeOf n j (level n K j (leaves n ps).val).val).body i =
        List.replicate (levelSize K (2 * m + 1) i - 1) K ++ [r]) ∧
      kidsAt (j + 1) (nodeOf n j (level n K j (leaves n ps).val).val).body (j + 1) = [levelSize K (2 * m + 1) j] := fun n m j ps h => by
    have hl : (leaves n ps).val.length = 2 * m + 1 := by rw [W8.length_leaves, h]
    obtain ⟨h1, h2⟩ := level_shape (K := K) (by omega) n (leaves n ps).val (by omega) j
    rw [hl] at h1 h2
    refine ⟨fun i hi => ?_, fun i hi hi' => ?_, ?_⟩
    · rw [(nodePre_kids n j _ i hi).1]; exact h1 i hi
    · rw [(nodePre_kids n j _ i hi').2.1]; exact h2 i hi hi'
    · rw [(nodePre_kids n j _ j le_rfl).2.2, W8.length_level (by omega), hl, levelSize_eq]
  intro S N
  have e : N = 2 * (cellPts a.toArray 0 a.toArray.size).val.length + 1 := by rw [hm]
  rw [e]
  exact key _ _ _ _ (msort_length _ _ _)

end RangeLIS.PaperText
