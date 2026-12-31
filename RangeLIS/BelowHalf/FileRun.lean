module

public import RangeLIS.BelowHalf.FileStep
public import RangeLIS.BelowHalf.GridWord
public import RangeLIS.GapTT

/-!
# Range LIS with both operations below `√n`, part 2: the sorted file over a run

For every array `A` of `n` integers and every list `as` of assignments in range, from the file `buildS A`:

* **`file_run`**: the file is right for the present array; all phases together are legal; they lead from the first slots to the present ones. So
  **every state between two phases** is proper, also inside a rewrite.
* **`file_phases`, `file_cost`**: at most `20 lg² n` phases and `240 lg² n` steps for each assignment on average, **in every prefix** (`as` is any
  list, so it is any prefix). One assignment alone has at most `4 n` phases (`assignS_phases`).
* `buildS_spec`: preprocessing takes at most `50 (n + 1) lg n` steps. `file_cells`: the file has at most `29 (n + 1)` cells at any time.
* **`file_answer`**: `LIS(A[l..r])` of the present array is a score of the present grid. `mirror_spec`, `pointsS_spec`: the mirror after any number of phases is
  the state between these phases, and its points are listed in `slots + 1` steps.

`lg n = ⌊log₂ (n + 2)⌋ + 1` (`RangeLIS.PivotAlg.lg`), the number `L`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps Gap
open PivotAlg (lg)

/-! ### Preprocessing -/

theorem pairS_spec : ∀ (A : List ℤ) (k : ℕ),
    (pairS k A).val = (List.range A.length).map (fun i => (k + i, A.getD i 0)) ∧ (pairS k A).cost = A.length + 1
  | [], k => ⟨rfl, rfl⟩
  | v :: A, k => by
    obtain ⟨h1, h2⟩ := pairS_spec A (k + 1)
    simp only [pairS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, List.length_cons]
    refine ⟨?_, by omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
    exact Prod.ext (by simp only; omega) rfl

/-- The indices in the order of their keys. -/
theorem sorted_indices (A : List ℤ) : let ps := (List.range A.length).map fun p => (p, A.getD p 0)
    ((keySort ps).map Prod.fst).Perm (List.range A.length) ∧ ((keySort ps).map Prod.fst).Pairwise (KeyLt A) := by
  intro ps
  have p1 : (keySort ps).Perm ps := List.perm_insertionSort _ _
  have h0 : ps.map Prod.fst = List.range A.length := by simp [ps, Function.comp_def]
  have hm : ∀ x ∈ keySort ps, x.2 = A.getD x.1 0 := fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 (p1.subset hx); rfl
  have nd : (keySort ps).Nodup := p1.nodup_iff.2 (List.Nodup.of_map Prod.fst (by rw [h0]; exact List.nodup_range))
  refine ⟨h0 ▸ p1.map Prod.fst, List.pairwise_map.2 ?_⟩
  refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => ?_) ((keySort_sorted ps).and nd)
  have h1 := (key_lt_iff x y).1 (lt_of_le_of_ne hxy.1 fun e => hxy.2 (key_inj e))
  rw [hm x hx, hm y hy] at h1
  exact h1

/-- **Preprocessing.** -/
theorem buildS_spec (A : List ℤ) : FileInv A (buildS A).val ∧ (buildS A).val.pot = 0 ∧ (buildS A).cost ≤ 50 * (A.length + 1) * lg A.length := by
  set ps : List Pt := (List.range A.length).map fun p => (p, A.getD p 0) with hps
  set ks := (keySort ps).map Prod.fst with hks
  obtain ⟨h1, h2⟩ := sorted_indices A
  have hl : ps.length = A.length := by simp [hps]
  obtain ⟨a1, a2⟩ := pairS_spec A 0
  simp only [Nat.zero_add] at a1
  have m1 : (msort keyLe A.length ps).1 = keySort ps := by rw [← hl]; exact SqrtAlg.msort_eq_keySort ps
  have m2 := msort_cost keyLe A.length (Nat.log 2 A.length + 1) ps (by rw [hl]; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le)
  have hc : (keySort ps).map (fun q : Pt => (q.1 : ℤ)) = ks.map Nat.cast := by rw [hks, List.map_map]; rfl
  have hk : (ks.map (Nat.cast : ℕ → ℤ)).length ≤ A.length := by rw [List.length_map, h1.length_eq, List.length_range]
  have hs : (keySort ps).length = A.length := by rw [← hl]; exact (List.perm_insertionSort _ _).length_eq
  have g1 := gapStart_val A.length (ks.map Nat.cast)
  have g2 := start_inv hk
  have g3 := cells_start hk
  have g4 := prep_le hk
  have g5 := length_startArr hk
  have g6 := start_s A.length (ks.map Nat.cast)
  have v : (buildS A).val = ⟨start A.length (ks.map Nat.cast), ((startArr A.length (ks.map Nat.cast)).map decode).toArray, A.toArray⟩ := by
    simp only [buildS, val_bind, val_pure, val_toArrayL, val_ofPair, val_mapL, List.size_toArray, a1, ← hps, m1, hc, g1, g6, g3]
  have k : (buildS A).cost = 1 + (A.length + 1 + (A.length + 1 + ((msort keyLe A.length ps).2 + (A.length + 1 +
      ((gapStart A.length (ks.map Nat.cast)).cost + ((cellsLay (slotS A.length) (start A.length (ks.map Nat.cast)).lay []).cost +
        (slotN A.length + 1 + (slotN A.length + 1)))))))) := by
    simp only [buildS, cost_bind, cost_tick, cost_pure, val_bind, val_pure, val_toArrayL, cost_toArrayL, val_ofPair, cost_ofPair, val_mapL, cost_mapL,
      List.size_toArray, a1, a2, ← hps, m1, hs, hc, g1, g6, g3, g5, List.length_map, Nat.add_zero]
  refine ⟨⟨ks, ?_, h1⟩, ?_, ?_⟩
  · rw [v]
    exact ⟨rfl, rfl, g2, h2, fun p hp => List.mem_range.1 (h1.subset hp)⟩
  · rw [v, File.pot]
    have : Gap.pot (slotS A.length) (slotH A.length) (start A.length (ks.map Nat.cast)).lay = 0 := (gapBuild_spec (fits A.length) hk).2.1
    exact Nat.mul_eq_zero.2 (Or.inr this)
  · rw [k]
    have h3 := slotN_le A.length
    have h4 := two_le_lg A.length
    have h5 : Nat.log 2 A.length + 1 ≤ lg A.length := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have h6 : 4 * ps.length * (Nat.log 2 A.length + 1) ≤ 4 * (A.length * lg A.length) := by
      rw [hl, Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ h5)
    have h7 : A.length * 2 ≤ A.length * lg A.length := Nat.mul_le_mul_left _ h4
    have h8 : 50 * (A.length + 1) * lg A.length = 50 * (A.length * lg A.length) + 50 * lg A.length := by ring
    rw [h8]
    omega

theorem length_arrayRun (A : List ℤ) (as : List (ℕ × ℤ)) : (arrayRun A as).length = A.length := by
  induction as generalizing A with
  | nil => rfl
  | cons a as ih => rw [arrayRun, List.foldl_cons]; exact (ih _).trans (List.length_set ..)

/-! ### Assignments -/

/-- From any right file: everything about a run, with the potential at both ends. -/
theorem run_all : ∀ (as : List (ℕ × ℤ)) {A : List ℤ} {F : File}, FileInv A F → (∀ a ∈ as, a.1 < A.length) →
    FileInv (arrayRun A as) (fileRun F as) ∧ Legal A.length F.slots (filePhases F as) ∧ after F.slots (filePhases F as) = (fileRun F as).slots ∧
      (filePhases F as).length ≤ as.length * (4 * A.length) ∧
      (filePhases F as).length + 2 * (fileRun F as).pot ≤ 2 * F.pot + as.length * (20 * lg A.length ^ 2) ∧
      fileCost F as + 22 * (fileRun F as).pot ≤ 22 * F.pot + as.length * (240 * lg A.length ^ 2)
  | [], A, F, h, _ => ⟨h, trivial, rfl, by simp [filePhases], by simp [filePhases, fileRun], by simp [fileCost, fileRun]⟩
  | a :: as, A, F, h, has => by
    have hp := has a (by simp)
    have hl : (A.set a.1 a.2).length = A.length := List.length_set ..
    obtain ⟨a1, a2, a3⟩ := assignS_spec h hp a.2
    obtain ⟨b1, b2⟩ := assignS_phases h hp a.2
    have c1 := assignS_cost h hp a.2
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := run_all as a1 fun b hb => by rw [hl]; exact has b (by simp [hb])
    rw [hl] at d2 d4 d5 d6
    have e1 : fileRun F (a :: as) = fileRun (assignS F a.1 a.2).val.1 as := rfl
    have e2 : arrayRun A (a :: as) = arrayRun (A.set a.1 a.2) as := rfl
    rw [e1, e2, filePhases, fileCost, List.length_append, List.length_cons, after_append, a3, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul,
      Nat.one_mul, Nat.one_mul]
    exact ⟨d1, a2.append (by rw [a3]; exact d2), d3, by omega, by omega, by omega⟩

/-- **All assignments**: right and legal. -/
theorem file_run (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length) :
    let F := (buildS A).val
    FileInv (arrayRun A as) (fileRun F as) ∧ Legal A.length F.slots (filePhases F as) ∧
      after F.slots (filePhases F as) = (fileRun F as).slots := by
  obtain ⟨h1, h2, h3, -⟩ := run_all as (buildS_spec A).1 has
  exact ⟨h1, h2, h3⟩

theorem file_phases (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length) :
    (filePhases (buildS A).val as).length ≤ as.length * (20 * lg A.length ^ 2) := by
  have h := (run_all as (buildS_spec A).1 has).2.2.2.2.1
  rw [(buildS_spec A).2.1] at h
  omega

theorem file_cost (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length) :
    fileCost (buildS A).val as ≤ as.length * (240 * lg A.length ^ 2) := by
  have h := (run_all as (buildS_spec A).1 has).2.2.2.2.2
  rw [(buildS_spec A).2.1] at h
  omega

/-- The same without the average, for the number of dates in a run. -/
theorem file_phases_abs (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length) :
    (filePhases (buildS A).val as).length ≤ as.length * (4 * A.length) := by
  exact (run_all as (buildS_spec A).1 has).2.2.2.1

theorem file_cells {A : List ℤ} {F : File} (h : FileInv A F) : F.cells ≤ 29 * (A.length + 1) := by
  have hs := h.length_slots
  obtain ⟨ks, h1, h2⟩ := h
  have c1 := cells_le h1.gap.good
  have c2 : F.gap.lay.cnt = A.length := by rw [h1.gap.cnt, List.length_map, h2.length_eq, List.length_range]
  have c3 : F.own.size = slotN A.length := by rw [← hs]; exact (Array.length_toList ..).symm
  have c4 : F.keys.size = A.length := by rw [h1.keys]; exact List.size_toArray ..
  have c5 : 4 * 2 ^ slotH A.length ≤ slotN A.length := Nat.mul_le_mul_right _ (by have := two_le_lg A.length; unfold slotS; omega)
  have c6 := slotN_succ_le A.length
  unfold File.cells
  omega

/-- **The answer to a query on the present file.** -/
theorem file_answer {A : List ℤ} {F : File} (h : FileInv A F) (l r : ℕ) :
    (rangeLis (A.map some) l r : ℤ) = WaveLIS.score (gridOf F.slots) (0, 2 * l) (wide F.slots, 2 * r + 2) := by
  exact answer h.holds l r

/-! ### The mirror -/

/-- One phase in the mirror. -/
theorem mirS_spec (M : Array (Option ℕ)) (z : Phase) : (mirS M z).val.toList = Phase.act M.toList z ∧ (mirS M z).cost = 1 := by
  exact ⟨by rw [mirS, val_writeA, Array.toList_setIfInBounds]; rfl, rfl⟩

/-- The mirror after a list of phases, starting as a copy of the slots. -/
theorem mirror_spec (M : Array (Option ℕ)) (zs : List Phase) :
    (zs.foldl (fun M z => (mirS M z).val) M).toList = after M.toList zs := by
  induction zs generalizing M with
  | nil => rfl
  | cons z zs ih => rw [List.foldl_cons, ih, (mirS_spec M z).1]; rfl

theorem pointsS_go (M : Array (Option ℕ)) : ∀ (k : ℕ) (acc : List WaveLIS.Point), k ≤ M.size →
    (pointsS M k acc).val = gridOf (M.toList.take k) ++ acc ∧ (pointsS M k acc).cost = k + 1
  | 0, acc, _ => ⟨rfl, rfl⟩
  | k + 1, acc, h => by
    have hk : k < M.toList.length := by rw [Array.length_toList]; omega
    have g : M.getD k none = M.toList[k] := by rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hk]; rfl
    have t : gridOf (M.toList.take (k + 1)) = gridOf (M.toList.take k) ++ pointsFrom k [M.toList[k]] := by
      rw [List.take_succ_eq_append_getElem hk, gridOf, pointsFrom_append, Nat.zero_add, List.length_take_of_le hk.le]; rfl
    rw [pointsS, t]
    simp only [val_bind, cost_bind, cost_tick, g]
    cases M.toList[k] with
    | none =>
      obtain ⟨a, b⟩ := pointsS_go M k acc (by omega)
      exact ⟨by rw [a]; simp [pointsFrom], by rw [b]; omega⟩
    | some p =>
      obtain ⟨a, b⟩ := pointsS_go M k ((2 * (k : ℤ) + 2, 2 * (p : ℤ) + 2) :: acc) (by omega)
      exact ⟨by rw [a]; simp [pointsFrom], by rw [b]; omega⟩

theorem pointsS_spec (M : Array (Option ℕ)) :
    (pointsS M M.size []).val = gridOf M.toList ∧ (pointsS M M.size []).cost = M.size + 1 := by
  obtain ⟨a, b⟩ := pointsS_go M M.size [] le_rfl
  rw [List.append_nil, ← Array.length_toList, List.take_length] at a
  exact ⟨a, b⟩

end RangeLIS.BelowHalf
