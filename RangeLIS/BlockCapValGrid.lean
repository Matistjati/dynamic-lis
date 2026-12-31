module

public import RangeLIS.BlockCapFold
public import RangeLIS.StaticMain

/-!
# The node of a block and the grid of its keys

A part of a larger file of the development: only what the theorems and tests of this project use, `nodeKeys`,
`keySort_perm`, `mem_nodeKeys`, `nodup_of_pw`, `nodeKeys_pairwise`, `filter_eq_drop_take`, `winD_nodeKeys`,
`rangeLis_transposed`.
-/

@[expose] public section

namespace RangeLIS

open Steps

/-! ### Nodes -/

/-- The keys of `D`, increasing. -/
def nodeKeys (D : List Pt) : List Key := (keySort D).map key

theorem keySort_perm (D : List Pt) : (keySort D).Perm D := List.perm_insertionSort _ D

theorem mem_nodeKeys {D : List Pt} {k : Key} : k ∈ nodeKeys D ↔ ∃ p ∈ D, key p = k := by
  unfold nodeKeys
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, h⟩; exact ⟨p, (keySort_perm D).mem_iff.1 hp, h⟩
  · rintro ⟨p, hp, h⟩; exact ⟨p, (keySort_perm D).mem_iff.2 hp, h⟩

theorem nodup_of_pw {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) : D.Nodup :=
  hD.imp fun h e => by subst e; exact lt_irrefl _ h

theorem nodeKeys_pairwise {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) :
    (nodeKeys D).Pairwise (· < ·) := by
  unfold nodeKeys
  rw [List.pairwise_map]
  have hnd : (keySort D).Nodup := (keySort_perm D).nodup_iff.2 (nodup_of_pw hD)
  exact ((keySort_sorted D).and hnd).imp fun ⟨h1, h2⟩ =>
    lt_of_le_of_ne h1 fun e => h2 (key_inj e)

/-! ### The window oracle -/

/-- A filter that keeps exactly the indices `i ≤ q < j`. -/
theorem filter_eq_drop_take {α : Type} (p : α → Bool) : ∀ (L : List α) (i j : ℕ),
    (∀ q (h : q < L.length), p L[q] = true ↔ i ≤ q ∧ q < j) → L.filter p = (L.take j).drop i
  | [], i, j, _ => by simp
  | x :: L, i, j, h => by
    have h0 := h 0 (by simp)
    have hs : ∀ q (hq : q < L.length), p L[q] = true ↔ i ≤ q + 1 ∧ q + 1 < j := fun q hq => by
      have := h (q + 1) (by simpa using hq)
      simpa using this
    simp only [List.getElem_cons_zero] at h0
    rcases j with _ | j
    · rw [List.take_zero, List.drop_nil, List.filter_eq_nil_iff]
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hy
      rw [h q hq]; omega
    · rw [List.take_succ_cons]
      rcases i with _ | i
      · rw [List.filter_cons_of_pos (h0.2 ⟨le_rfl, by omega⟩), List.drop_zero,
          filter_eq_drop_take p L 0 j (fun q hq => by rw [hs q hq]; omega), List.drop_zero]
      · rw [List.filter_cons_of_neg (fun hp => by have := h0.1 hp; omega), List.drop_succ_cons,
          filter_eq_drop_take p L i j (fun q hq => by rw [hs q hq]; omega)]

section Win

variable {D : List Pt}

/-- A window of `D` between two of its keys is a range of indices of the transposed sequence. -/
theorem winD_nodeKeys (hD : D.Pairwise (fun x y => x.1 < y.1)) {i j : ℕ}
    (hi : i ≤ (nodeKeys D).length) (hj : j ≤ (nodeKeys D).length) :
    winD D (kAt (nodeKeys D) i) (kAt (nodeKeys D) j) =
      lis ((((keySort D).take j).drop i).map fun p => (p.1 : ℤ)) := by
  have hks := nodeKeys_pairwise hD
  have hlen : (nodeKeys D).length = (keySort D).length := by simp [nodeKeys]
  rw [winD_eq_transpose D hD, filter_eq_drop_take _ (keySort D) i j fun q hq => ?_]
  have hk : (key (keySort D)[q] : WithBot Key) = kAt (nodeKeys D) (q + 1) := by
    rw [kAt_succ _ (by omega)]
    simp [nodeKeys]
  rw [inWin_kAt_iff hks hi hj (by omega : q + 1 ≤ _) hk]
  omega

theorem rangeLis_transposed (L : List Pt) {i j : ℕ} (hij : i < j) :
    rangeLis (L.map fun p => (some (p.1 : ℤ) : Option ℤ)) i (j - 1) =
      lis (((L.take j).drop i).map fun p => (p.1 : ℤ)) := by
  unfold rangeLis seg vals
  rw [show j - 1 + 1 = j by omega, ← List.map_take, ← List.map_drop, List.filterMap_map]
  congr 1
  rw [← List.filterMap_eq_map]
  rfl

end Win

end RangeLIS
