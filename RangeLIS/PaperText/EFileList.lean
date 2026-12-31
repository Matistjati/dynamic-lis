import RangeLIS.BelowHalf.FileRun

/-!
# `E*.lean`, part 27: `lem:file` (a section of an earlier version of the text), first half: the states inside one assignment, for the counted file of the library

`FileStep.lean` says that all states inside an assignment have no position twice. The text says more: they are sorted. Here this is proved. Slots and positions count from 0 in this file.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)

/-- the positions in the slots are sorted by their keys in `A` -/
def SortedL (A : List ℤ) (f : BelowHalf.Slots) : Prop := ∀ (i j p q : ℕ), i < j → f[i]? = some (some p) → f[j]? = some (some q) → KeyLt A p q

theorem SortedL.of_owners {A : List ℤ} {f : BelowHalf.Slots} (h : (owners f).Pairwise (KeyLt A)) : SortedL A f := by
  intro i j p q ij hi hj
  rw [owners, List.pairwise_filterMap, List.pairwise_iff_getElem] at h
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.1 hj
  exact h i j li lj ij p (by rw [ei]; rfl) q (by rw [ej]; rfl)

/-- `f` has nothing that `g` does not have -/
def Sub (f g : BelowHalf.Slots) : Prop := ∀ i p : ℕ, f[i]? = some (some p) → g[i]? = some (some p)

theorem SortedL.sub {A : List ℤ} {f g : BelowHalf.Slots} (h : SortedL A g) (s : Sub f g) : SortedL A f := fun i j p q ij hi hj => h i j p q ij (s i p hi) (s j q hj)

theorem Sub.trans {f g h : BelowHalf.Slots} (a : Sub f g) (b : Sub g h) : Sub f h := fun i p e => b i p (a i p e)

theorem sub_clear (f : BelowHalf.Slots) {z : Phase} (h : z.fill = false) : Sub (Phase.act f z) f := by
  intro i p e
  simp only [Phase.act, h, Bool.false_eq_true, ite_false, List.getElem?_set] at e
  split_ifs at e with h1 h2 <;> first | exact e | simp at e

theorem sub_fill {n : ℕ} {f : BelowHalf.Slots} {z : Phase} (h : z.fill = true) (ok : z.Ok n f) : Sub f (Phase.act f z) := by
  intro i p e
  simp only [Phase.Ok, h, ite_true] at ok
  have ne : z.slot ≠ i := fun q => by rw [← q, ok.1] at e; simp at e
  rw [Phase.act, List.getElem?_set_ne ne]; exact e

theorem sub_clears : ∀ (zs : List Phase) (f : BelowHalf.Slots), (∀ z ∈ zs, z.fill = false) → Sub (after f zs) f
  | [], _, _ => fun _ _ e => e
  | z :: zs, f, h => (sub_clears zs (Phase.act f z) fun x hx => h x (by simp [hx])).trans (sub_clear f (h z (by simp)))

theorem sub_fills {n : ℕ} : ∀ (zs : List Phase) (f : BelowHalf.Slots), (∀ z ∈ zs, z.fill = true) → Legal n f zs → Sub f (after f zs)
  | [], _, _, _ => fun _ _ e => e
  | z :: zs, f, h, l => (sub_fill (h z (by simp)) l.1).trans (sub_fills zs (Phase.act f z) (fun x hx => h x (by simp [hx])) l.2)

theorem Legal.left {n : ℕ} : ∀ {zs zs' : List Phase} {f : BelowHalf.Slots}, Legal n f (zs ++ zs') → Legal n f zs ∧ Legal n (after f zs) zs'
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _, _, h => ⟨⟨h.1, (Legal.left h.2).1⟩, (Legal.left h.2).2⟩

/-- "The slots that a new distribution changes are first all emptied and then filled. So … since the elements stand in the final order as soon as they are written, all states are sorted." -/
theorem states_sorted {n : ℕ} {A : List ℤ} {f : BelowHalf.Slots} {c g : List Phase} (hc : ∀ z ∈ c, z.fill = false) (hg : ∀ z ∈ g, z.fill = true) (l : Legal n f (c ++ g))
    (s : SortedL A f) (s' : SortedL A (after f (c ++ g))) : ∀ x y, c ++ g = x ++ y → SortedL A (after f x) := by
  intro x y e
  rcases List.append_eq_append_iff.1 e with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
  · refine s'.sub ?_
    rw [← List.append_assoc, after_append f (c ++ w) y]
    refine sub_fills (n := n) y _ (fun z hz => hg z (by simp [hz])) ?_
    rw [← List.append_assoc] at l
    exact (Legal.left l).2
  · exact s.sub (sub_clears x f fun z hz => hc z (by simp [hz]))

/-- one assignment as two rewrites: the position is taken out of the file, its value is written, and it is put in again -/
theorem assign_two {A : List ℤ} {ks : List ℕ} {F : File} (hK : Keeps A ks F) (hperm : ks.Perm (List.range A.length)) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    ∃ (E : File) (z₁ z₂ : List Phase), (assignS F p v).val.2 = z₁ ++ z₂ ∧ (owners E.slots).Pairwise (KeyLt A) ∧ (owners E.slots).Pairwise (KeyLt (A.set p v)) ∧ p ∉ owners E.slots ∧
      Legal A.length F.slots z₁ ∧ after F.slots z₁ = E.slots ∧ Legal A.length E.slots z₂ ∧ after E.slots z₂ = (assignS F p v).val.1.slots ∧
      (∃ c f, z₁ = c ++ f ∧ (∀ z ∈ c, z.fill = false) ∧ ∀ z ∈ f, z.fill = true) ∧ ∃ c f, z₂ = c ++ f ∧ (∀ z ∈ c, z.fill = false) ∧ ∀ z ∈ f, z.fill = true := by
  have hn : ks.length = A.length := by rw [hperm.length_eq, List.length_range]
  have hmem : p ∈ ks := hperm.mem_iff.2 (List.mem_range.2 hp)
  have hkey : F.keys.getD p 0 = A.getD p 0 := by rw [hK.keys]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  obtain ⟨r1, r2, r3⟩ := rankS_spec hK p
  obtain ⟨i, hi, hip⟩ := List.getElem_of_mem hmem
  have hr : (rankS F (A.getD p 0) p).val = i := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact KeyLt.irrefl A p (by have := (r2 i hi).1 hlt; rwa [hip] at this)
    · have h1 := List.pairwise_iff_getElem.1 hK.sorted _ i (by omega) hi hlt
      rw [hip] at h1
      exact lt_irrefl _ ((r2 _ (by omega)).2 h1)
  set ks₁ := ks.eraseIdx i with hks₁
  have her : ks₁ = ks.erase p := by rw [hks₁, ← hip]; exact (List.Nodup.erase_getElem hK.nodup i hi).symm
  have s1 : ks₁.Sublist ks := List.eraseIdx_sublist ..
  have e1 : applyOp A.length (ks.map (Nat.cast : ℕ → ℤ)) (.del i) = ks₁.map Nat.cast := by
    rw [applyOp, eraseIdx_eq, hks₁, List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop]
  obtain ⟨a1, a2, a3, ⟨c₁, f₁, a4, a5, a6, -⟩, -⟩ := rewriteS_spec hK (.del i) e1 (hK.sorted.sublist s1) fun q hq => hK.lt q (s1.subset hq)
  set D := rewriteS F (.del i) with hD
  have hn₁ : ks₁.length + 1 = A.length := by rw [hks₁, List.length_eraseIdx_of_lt hi]; omega
  have hp₁ : p ∉ ks₁ := by rw [her]; exact fun hm => (hK.nodup.mem_erase_iff.1 hm).1 rfl
  have hW := a1.write hp₁ v
  set E : File := ⟨D.val.1.gap, D.val.1.own, D.val.1.keys.setIfInBounds p v⟩ with hE
  have hl : (A.set p v).length = A.length := List.length_set ..
  -- the end of the assignment, from the library
  obtain ⟨b1, -, -⟩ := assignS_spec ⟨ks, hK, hperm⟩ hp v
  have v1 : (assignS F p v).val = ((rewriteS E (.ins (rankS E v p).val p)).val.1, D.val.2 ++ (rewriteS E (.ins (rankS E v p).val p)).val.2) := by
    simp only [assignS, val_bind, val_pure, val_writeA, val_appendL, hkey, hr, ← hD, ← hE]
  obtain ⟨q1, q2, -⟩ := rankS_spec hW p
  rw [getD_set_self A v hp] at q1 q2
  set j := (rankS E v p).val with hj
  set ks₂ := ks₁.take j ++ p :: ks₁.drop j with hks₂
  have e2 : applyOp (A.set p v).length (ks₁.map (Nat.cast : ℕ → ℤ)) (.ins j p) = ks₂.map Nat.cast := by
    rw [applyOp, ite_eq_left (by rw [List.length_map, hl]; omega), insertIdx_eq _ _ j (by rw [List.length_map]; exact q1), hks₂,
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
  obtain ⟨-, b2, b3, ⟨c₂, f₂, b4, b5, b6, -⟩, -⟩ :=
    rewriteS_spec hW (.ins j p) e2 hs₂ fun q hq => by rw [hl]; exact List.mem_range.1 (hperm₂.subset hq)
  rw [hl] at b2
  have s2 := a1.owners
  refine ⟨E, D.val.2, (rewriteS E (.ins j p)).val.2, by rw [v1], ?_, by rw [hW.owners]; exact hW.sorted, by rw [hW.owners]; exact hp₁, a2, a3, b2, by rw [b3, v1], ⟨c₁, f₁, a4, a5, a6⟩, c₂, f₂, b4, b5, b6⟩
  change (owners D.val.1.slots).Pairwise _
  rw [s2]; exact a1.sorted

/-- **All states inside an assignment are sorted**: by the old keys until the position has left the file, by the new keys from then on. -/
theorem assign_sorted {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    ∃ z₁ z₂, (assignS F p v).val.2 = z₁ ++ z₂ ∧ p ∉ owners (after F.slots z₁) ∧ (∀ x y, z₁ = x ++ y → SortedL A (after F.slots x)) ∧
      ∀ x y, z₂ = x ++ y → SortedL (A.set p v) (after F.slots (z₁ ++ x)) := by
  have new := (assignS_spec h hp v).1.holds.2
  have old := h.holds.2
  obtain ⟨ks, hK, hperm⟩ := h
  obtain ⟨E, z₁, z₂, e, s1, s2, no, l1, a1, l2, a2, ⟨c₁, f₁, rfl, c1, f1⟩, c₂, f₂, rfl, c2, f2⟩ := assign_two hK hperm hp v
  refine ⟨_, _, e, by rw [a1]; exact no, states_sorted c1 f1 l1 (.of_owners old) (by rw [a1]; exact .of_owners s1), fun x y q => ?_⟩
  rw [after_append, a1]
  exact states_sorted c2 f2 l2 (.of_owners s2) (by rw [a2]; exact .of_owners new) x y q

end E
end RangeLIS.PaperText
