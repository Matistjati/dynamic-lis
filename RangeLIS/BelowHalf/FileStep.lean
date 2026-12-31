module

public import RangeLIS.BelowHalf.FileOrder

/-!
# Range LIS with both operations below `√n`, part 2: one assignment in the sorted file

`FileInv A F`: `F` is a right file for the array `A`. `F.pot` is the potential (`Gap.pot`, times `2 s`).

* **`assignS_spec`**: for `p < n` the new file is right for `A[p] := v`; the phases are **legal**, so all states between them are proper, and they lead from
  the old slots to the new ones.
* `assignS_phases`: one assignment has at most `4 n` phases (the proof on paper: four times the size of the file), and at most `20 lg² n` plus the
  loss of twice the potential.
* `assignS_cost`: it costs at most `240 lg² n` steps plus the loss of 22 times the potential.
* `assignS_clear_first`: in each of the two rewrites the cleared slots come before the filled ones.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps Gap
open PivotAlg (lg)

/-- `F` is a file for the array `A`. -/
def FileInv (A : List ℤ) (F : File) : Prop := ∃ ks, Keeps A ks F ∧ ks.Perm (List.range A.length)

theorem FileInv.holds {A : List ℤ} {F : File} (h : FileInv A F) : Holds A F.slots := by
  obtain ⟨ks, h1, h2⟩ := h
  rw [Holds, h1.owners]
  exact ⟨h2, h1.sorted⟩

theorem FileInv.length_slots {A : List ℤ} {F : File} (h : FileInv A F) : F.slots.length = slotN A.length := by
  obtain ⟨ks, h1, -⟩ := h
  rw [h1.own, List.length_map, slotLen h1.gap]

theorem getD_set_ne (A : List ℤ) {p q : ℕ} (v : ℤ) (h : q ≠ p) : (A.set p v).getD q 0 = A.getD q 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h.symm]

theorem getD_set_self (A : List ℤ) {p : ℕ} (v : ℤ) (h : p < A.length) : (A.set p v).getD p 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

/-- An assignment to an index that is not in the file does not change what the file is worth. -/
theorem Keeps.write {A : List ℤ} {ks : List ℕ} {F : File} (h : Keeps A ks F) {p : ℕ} (hp : p ∉ ks) (v : ℤ) :
    Keeps (A.set p v) ks ⟨F.gap, F.own, F.keys.setIfInBounds p v⟩ := by
  have hl : (A.set p v).length = A.length := List.length_set ..
  refine ⟨by rw [h.keys]; simp, by rw [hl]; exact h.own, by rw [hl]; exact h.gap, ?_, by rw [hl]; exact h.lt⟩
  refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => ?_) h.sorted
  unfold KeyLt at hxy ⊢
  rwa [getD_set_ne A v (ne_of_mem_of_not_mem hx hp), getD_set_ne A v (ne_of_mem_of_not_mem hy hp)]

/-- **Everything about one assignment**: `w₁`, `w₂` are the numbers of slots that the two rewrites write. -/
theorem assignS_all {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    let R := assignS F p v
    let S := (2 * slotH A.length + 1) * slotS A.length
    ∃ (E : File) (c₁ f₁ c₂ f₂ : List Phase) (w₁ w₂ : ℕ), FileInv (A.set p v) R.val.1 ∧ R.val.2 = (c₁ ++ f₁) ++ (c₂ ++ f₂) ∧
      Legal A.length F.slots (c₁ ++ f₁) ∧ after F.slots (c₁ ++ f₁) = E.slots ∧ (owners E.slots).Perm ((List.range A.length).erase p) ∧
      Legal A.length E.slots (c₂ ++ f₂) ∧ after E.slots (c₂ ++ f₂) = R.val.1.slots ∧
      (∀ z ∈ c₁ ++ c₂, z.fill = false) ∧ (∀ z ∈ f₁ ++ f₂, z.fill = true) ∧ R.val.2.length ≤ 4 * A.length ∧
      R.val.2.length ≤ 2 * (w₁ + w₂) ∧ w₁ + w₂ + R.val.1.pot ≤ F.pot + 2 * S ∧
      R.cost ≤ 22 * (w₁ + w₂) + 2 * lg A.length ^ 2 + 8 * lg A.length + 17 := by
  intro R S
  obtain ⟨ks, hK, hperm⟩ := h
  have hn : ks.length = A.length := by rw [hperm.length_eq, List.length_range]
  have hmem : p ∈ ks := hperm.mem_iff.2 (List.mem_range.2 hp)
  have hkey : F.keys.getD p 0 = A.getD p 0 := by rw [hK.keys]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  -- the old place
  obtain ⟨r1, r2, r3⟩ := rankS_spec hK p
  obtain ⟨i, hi, hip⟩ := List.getElem_of_mem hmem
  have hr : (rankS F (A.getD p 0) p).val = i := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact KeyLt.irrefl A p (by have := (r2 i hi).1 hlt; rwa [hip] at this)
    · have h1 := List.pairwise_iff_getElem.1 hK.sorted _ i (by omega) hi hlt
      rw [hip] at h1
      exact lt_irrefl _ ((r2 _ (by omega)).2 h1)
  set ks₁ := ks.eraseIdx i with hks₁
  have her : ks₁ = ks.erase p := by
    rw [hks₁, ← hip]; exact (List.Nodup.erase_getElem hK.nodup i hi).symm
  have s1 : ks₁.Sublist ks := List.eraseIdx_sublist ..
  have e1 : applyOp A.length (ks.map (Nat.cast : ℕ → ℤ)) (.del i) = ks₁.map Nat.cast := by
    rw [applyOp, eraseIdx_eq, hks₁, List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop]
  obtain ⟨a1, a2, a3, ⟨c₁, f₁, a4, a5, a6, a7, a8⟩, w₁, a9, a10, a11⟩ :=
    rewriteS_spec hK (.del i) e1 (hK.sorted.sublist s1) fun q hq => hK.lt q (s1.subset hq)
  set D := rewriteS F (.del i) with hD
  have hn₁ : ks₁.length + 1 = A.length := by rw [hks₁, List.length_eraseIdx_of_lt hi]; omega
  have hp₁ : p ∉ ks₁ := by rw [her]; exact fun hm => (hK.nodup.mem_erase_iff.1 hm).1 rfl
  -- the new value, and the new place
  have hW := a1.write hp₁ v
  set E : File := ⟨D.val.1.gap, D.val.1.own, D.val.1.keys.setIfInBounds p v⟩ with hE
  have hl : (A.set p v).length = A.length := List.length_set ..
  obtain ⟨q1, q2, q3⟩ := rankS_spec hW p
  rw [getD_set_self A v hp] at q1 q2 q3
  rw [hl] at q3
  set j := (rankS E v p).val with hj
  set ks₂ := ks₁.take j ++ p :: ks₁.drop j with hks₂
  have e2 : applyOp (A.set p v).length (ks₁.map (Nat.cast : ℕ → ℤ)) (.ins j p) = ks₂.map Nat.cast := by
    rw [applyOp, if_pos (by rw [List.length_map, hl]; omega), insertIdx_eq _ _ j (by rw [List.length_map]; exact q1), hks₂,
      List.map_append, List.map_cons, List.map_take, List.map_drop]
  have p2 : ks₂.Perm (p :: ks₁) := by
    refine List.perm_middle.trans ?_
    rw [List.take_append_drop]
  have hs₂ : ks₂.Pairwise (KeyLt (A.set p v)) := by
    refine List.pairwise_append.2 ⟨hW.sorted.sublist (List.take_sublist ..), List.pairwise_cons.2 ⟨fun q hq => ?_,
      hW.sorted.sublist (List.drop_sublist ..)⟩, fun x hx y hy => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      rw [List.length_drop] at hm
      rw [List.getElem_drop]
      have h1 : ¬ KeyLt (A.set p v) ks₁[j + m] p := fun hk => by have := (q2 (j + m) (by omega)).2 hk; omega
      exact (KeyLt.total _ (ne_of_mem_of_not_mem (List.getElem_mem _) hp₁)).resolve_left h1
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take] at hm
      rw [List.getElem_take]
      have h1 := (q2 m (by omega)).1 (by omega)
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hy
        rw [List.length_drop] at hm'
        rw [List.getElem_drop]
        exact List.pairwise_iff_getElem.1 hW.sorted m (j + m') (by omega) (by omega) (by omega)
  have hperm₂ : ks₂.Perm (List.range A.length) := p2.trans ((List.Perm.cons p (her ▸ List.Perm.refl _)).trans
    ((List.perm_cons_erase hmem).symm.trans hperm))
  obtain ⟨b1, b2, b3, ⟨c₂, f₂, b4, b5, b6, b7, b8⟩, w₂, b9, b10, b11⟩ :=
    rewriteS_spec hW (.ins j p) e2 hs₂ fun q hq => by rw [hl]; exact List.mem_range.1 (hperm₂.subset hq)
  rw [hl] at b2 b10 b11
  have hn₂ : ks₂.length = A.length := by rw [hperm₂.length_eq, List.length_range]
  have v1 : R.val = ((rewriteS E (.ins j p)).val.1, D.val.2 ++ (rewriteS E (.ins j p)).val.2) := by
    simp only [R, assignS, val_bind, val_pure, val_writeA, val_appendL, hkey, hr, ← hD, ← hE, ← hj]
  have v2 : R.cost = 1 + ((rankS F (A.getD p 0) p).cost + (D.cost + (1 + ((rankS E v p).cost + ((rewriteS E (.ins j p)).cost +
      (D.val.2.length + 1)))))) := by
    simp only [R, assignS, cost_bind, cost_tick, cost_pure, val_writeA, cost_writeA, cost_appendL, hkey, hr, ← hD, ← hE, ← hj, Nat.add_zero]
  have hEs : E.slots = D.val.1.slots := rfl
  have hEp : E.pot = D.val.1.pot := rfl
  rw [hEp] at b10
  have hH := slotH_le A.length
  refine ⟨E, c₁, f₁, c₂, f₂, w₁, w₂, ⟨ks₂, by rw [v1]; exact b1, by rw [hl]; exact hperm₂⟩, by rw [v1, a4, b4], a4 ▸ a2, by rw [← a4]; exact a3, ?_,
    b4 ▸ b2, by rw [← b4, v1]; exact b3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW.owners, her]; exact hperm.erase p
  · exact fun z hz => (List.mem_append.1 hz).elim (a5 z) (b5 z)
  · exact fun z hz => (List.mem_append.1 hz).elim (a6 z) (b6 z)
  · rw [v1, a4, b4]; simp only [List.length_append]; omega
  · rw [v1, List.length_append]; omega
  · rw [v1]; simp only [S]; omega
  · rw [v2]; omega

/-- **One assignment**: right, and legal. -/
theorem assignS_spec {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    let R := (assignS F p v).val
    FileInv (A.set p v) R.1 ∧ Legal A.length F.slots R.2 ∧ after F.slots R.2 = R.1.slots := by
  obtain ⟨E, c₁, f₁, c₂, f₂, w₁, w₂, h1, h2, h3, h4, -, h5, h6, -⟩ := assignS_all h hp v
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]; exact h3.append (by rw [h4]; exact h5)
  · rw [h2, after_append, h4, h6]

/-- The phases are two rewrites, the second one with the index `p` missing at first; each clears before it fills. -/
theorem assignS_clear_first {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    ∃ c₁ f₁ c₂ f₂ : List Phase, (assignS F p v).val.2 = (c₁ ++ f₁) ++ (c₂ ++ f₂) ∧ (∀ z ∈ c₁ ++ c₂, z.fill = false) ∧
      (∀ z ∈ f₁ ++ f₂, z.fill = true) ∧ (owners (after F.slots (c₁ ++ f₁))).Perm ((List.range A.length).erase p) := by
  obtain ⟨E, c₁, f₁, c₂, f₂, w₁, w₂, h1, h2, h3, h4, h7, h5, h6, h8, h9, -⟩ := assignS_all h hp v
  exact ⟨c₁, f₁, c₂, f₂, h2, h8, h9, by rw [h4]; exact h7⟩

/-- The number of phases: absolute, and amortised. -/
theorem assignS_phases {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    let R := (assignS F p v).val
    R.2.length ≤ 4 * A.length ∧ R.2.length + 2 * R.1.pot ≤ 2 * F.pot + 20 * lg A.length ^ 2 := by
  obtain ⟨E, c₁, f₁, c₂, f₂, w₁, w₂, -, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := assignS_all h hp v
  have h4 := perOp_le A.length
  exact ⟨h1, by omega⟩

/-- The steps, amortised; everything is counted: searching, the tree, the phases, the two arrays. -/
theorem assignS_cost {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    (assignS F p v).cost + 22 * (assignS F p v).val.1.pot ≤ 22 * F.pot + 240 * lg A.length ^ 2 := by
  obtain ⟨E, c₁, f₁, c₂, f₂, w₁, w₂, -, -, -, -, -, -, -, -, -, -, -, h3, h4⟩ := assignS_all h hp v
  have h5 := perOp_le A.length
  have h6 := two_le_lg A.length
  have h7 : 2 * lg A.length ≤ lg A.length ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h6
  omega

end RangeLIS.BelowHalf
