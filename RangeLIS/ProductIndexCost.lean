module

public import RangeLIS.ProductIndex
public import RangeLIS.NodeCost

/-!
# The product index: counted cost, and the product work of one node update

A part of a larger file of the development: only what the theorems and tests of this project use, `rawL_length`,
`pBuild_parts`, `pBuild_cost`, `pBuild_shape`, `pQuery_cost`.
-/

@[expose] public section

namespace RangeLIS
namespace KP

theorem rawL_length (q : ℕ) (vs : List ℕ) : (rawL q vs).length = vs.length := by simp [rawL]

/-- The pieces of one build, with their counts and the shape of the tree. -/
theorem pBuild_parts (Ls Ds : List ℕ) (h : Ds.length = Ls.length) :
    (pBuild Ls Ds).2 ≤ 41 * Ls.length * (Nat.log 2 Ls.length + 2) + 6 ∧
    (pBuild Ls Ds).1.tree.depth ≤ Nat.log 2 Ls.length + 1 ∧
    (pBuild Ls Ds).1.tree.wid ≤ Ls.length ∧ (pBuild Ls Ds).1.dv.size = Ls.length := by
  simp only [pBuild]
  have hpow : Ls.length ≤ 2 ^ (Nat.log 2 Ls.length + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  rw [show Nat.log 2 Ls.length + 2 = (Nat.log 2 Ls.length + 1) + 1 by omega]
  generalize Nat.log 2 Ls.length + 1 = L at hpow ⊢
  have cA := msort_cost fstLe Ls.length L (rawL Ls.length Ls) (by rw [rawL_length]; exact hpow)
  have cB := msort_cost fstLe Ls.length L (rawL Ls.length Ds) (by rw [rawL_length, h]; exact hpow)
  have cS := msort_cost (fun x y : ℕ => decide (x ≤ y)) Ls.length L Ds (by rw [h]; exact hpow)
  have lA := msort_length fstLe Ls.length (rawL Ls.length Ls)
  have lB := msort_length fstLe Ls.length (rawL Ls.length Ds)
  have lS := msort_length (fun x y : ℕ => decide (x ≤ y)) Ls.length Ds
  rw [rawL_length] at cA cB lA lB
  rw [h] at cB cS lB lS
  generalize msort fstLe Ls.length (rawL Ls.length Ls) = A at cA lA ⊢
  generalize msort fstLe Ls.length (rawL Ls.length Ds) = B at cB lB ⊢
  generalize msort (fun x y : ℕ => decide (x ≤ y)) Ls.length Ds = S at cS lS ⊢
  have cP := ant_cost L 0 A.1 B.1
  have lP := (ant_length L 0 A.1 B.1).1
  rw [lA, lB] at cP
  rw [lA] at lP
  generalize ant L 0 A.1 B.1 = p at cP lP ⊢
  have lV : (p.1.1.map treePt).length = Ls.length := by rw [List.length_map, lP]
  have cT := mtBuild_cost (p.1.1.map treePt).length L (p.1.1.map treePt) (by rw [lV]; exact hpow)
  generalize mtBuild (p.1.1.map treePt).length (p.1.1.map treePt) = T at cT ⊢
  rw [lV] at cT
  refine ⟨?_, cT.2.1, cT.2.2, by simp [lS]⟩
  have c1 := cT.1
  linarith

/-- **Build cost.** -/
theorem pBuild_cost (Ls Ds : List ℕ) (h : Ds.length = Ls.length) :
    (pBuild Ls Ds).2 ≤ 41 * Ls.length * (Nat.log 2 Ls.length + 2) + 6 :=
  (pBuild_parts Ls Ds h).1

/-- Shape of the built tree: depth at most `⌊log₂ q⌋ + 1`, values per node at most `q`, and
the sorted array has `q` entries. -/
theorem pBuild_shape (Ls Ds : List ℕ) (h : Ds.length = Ls.length) :
    (pBuild Ls Ds).1.tree.depth ≤ Nat.log 2 Ls.length + 1 ∧
    (pBuild Ls Ds).1.tree.wid ≤ Ls.length ∧ (pBuild Ls Ds).1.dv.size = Ls.length :=
  (pBuild_parts Ls Ds h).2

/-- **Query cost.** One entry costs `O(log² q)` steps. -/
theorem pQuery_cost (Ls Ds : List ℕ) (h : Ds.length = Ls.length) (a b : ℕ) :
    (pQuery (pBuild Ls Ds).1 a b).2 ≤ 3 * (Nat.log 2 Ls.length + 2) ^ 2 := by
  obtain ⟨hd, hw, hs⟩ := pBuild_shape Ls Ds h
  set I := (pBuild Ls Ds).1
  set x := Nat.log 2 Ls.length
  have hw' : Nat.log 2 I.tree.wid ≤ x := Nat.log_mono_right hw
  have q1 := mtQuery_cost I.tree ((a + 1) * (I.q + 1) - 1) 0
  have q2 := mtQuery_cost I.tree ((a + 1) * (I.q + 1) - 1) ((b + 1) * (I.q + 1))
  have q3 := bsearch_probes (fun j => decide (b < I.dv.getD j 0)) 0 I.dv.size
  have hq3 : Nat.log 2 (I.dv.size - 0) = x := by rw [hs, Nat.sub_zero]
  rw [hq3] at q3
  have m : I.tree.depth * (Nat.log 2 I.tree.wid + 2) ≤ (x + 1) * (x + 2) :=
    Nat.mul_le_mul hd (by omega)
  simp only [pQuery]
  linarith

end KP

end RangeLIS
