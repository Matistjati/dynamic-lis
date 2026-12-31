module

public import RangeLIS.Corridor.WorstDefs
public import RangeLIS.Corridor.Wrap

/-!
# The worst-case variant: the lists of changed cells

`Lists.Inv n ro rn L`: `L.old` lists the cells of an array of `n` cells that the assignments `ro` touch, each once, `L.new` those that `rn` touch,
and the stamps say which cell is in which list. An assignment (`touch`) and the change of the period (`turn`) keep this.
-/

@[expose] public section

namespace RangeLIS.Corridor.Worst

open Steps Wrap

/-! ### The lists of changed cells -/

/-- `L.old` lists the cells of `ro`, `L.new` those of `rn`, and the stamps say so. -/
structure Lists.Inv (n : ℕ) (ro rn : List (ℕ × Option ℤ)) (L : Lists) : Prop where
  size : L.stamp.size = n
  le : ∀ i < n, L.stamp.getD i L.gen ≤ L.gen
  new : ∀ i < n, L.stamp.getD i L.gen = L.gen ↔ i ∈ L.new
  old : ∀ i < n, L.gen ≤ L.stamp.getD i L.gen + 1 ↔ i ∈ L.old
  nodupNew : L.new.Nodup
  nodupOld : L.old.Nodup
  memNew : ∀ i, i ∈ L.new ↔ i ∈ touched n rn
  memOld : ∀ i, i ∈ L.old ↔ i ∈ touched n ro

theorem mem_touched_snoc {n i x : ℕ} {rs : List (ℕ × Option ℤ)} {v : Option ℤ} :
    i ∈ touched n (rs ++ [(x, v)]) ↔ i ∈ touched n rs ∨ (i < n ∧ i = x) := by
  simp only [mem_touched, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]; tauto

variable {n : ℕ} {ro rn : List (ℕ × Option ℤ)} {L : Lists}

theorem Lists.inv_fresh (n : ℕ) : Lists.Inv n [] [] ⟨[], [], (List.replicate n 0).toArray, 2⟩ where
  size := by simp
  le := fun i hi => by simp [hi]
  new := fun i hi => by simp [hi]
  old := fun i hi => by simp [hi]
  nodupNew := List.nodup_nil
  nodupOld := List.nodup_nil
  memNew := fun i => by simp [touched_nil]
  memOld := fun i => by simp [touched_nil]

theorem Lists.Inv.touch (h : L.Inv n ro rn) (x : ℕ) (v : Option ℤ) :
    (L.touch x).val.Inv n (ro ++ [(x, v)]) (rn ++ [(x, v)]) := by
  -- a cell that is in `new` is in `old`
  have hsub : ∀ i < n, i ∈ L.new → i ∈ L.old := fun i hi h1 => (h.old i hi).1 (by rw [(h.new i hi).2 h1]; omega)
  unfold Lists.touch
  by_cases hs : L.stamp.getD x L.gen = L.gen
  · simp only [hs, ite_true, val_pure]
    refine ⟨h.size, h.le, h.new, h.old, h.nodupNew, h.nodupOld, fun i => ?_, fun i => ?_⟩
    · rw [h.memNew, mem_touched_snoc]
      refine ⟨Or.inl, fun h1 => h1.elim id ?_⟩
      rintro ⟨h2, rfl⟩
      exact (h.memNew i).1 ((h.new i h2).1 hs)
    · rw [h.memOld, mem_touched_snoc]
      refine ⟨Or.inl, fun h1 => h1.elim id ?_⟩
      rintro ⟨h2, rfl⟩
      exact (h.memOld i).1 (hsub i h2 ((h.new i h2).1 hs))
  · have hx : x < n := by
      by_contra h1
      exact hs (by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [h.size]; omega)]; rfl)
    have hsz := h.size
    have hget : ∀ i < n, (L.stamp.setIfInBounds x L.gen).getD i L.gen = if i = x then L.gen else L.stamp.getD i L.gen := by
      intro i hi
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases h2 : x = i
      · subst h2; simp [hsz, hx]
      · simp [h2, Ne.symm h2]
    have hxn : x ∉ L.new := fun h1 => hs ((h.new x hx).2 h1)
    have hle := h.le x hx
    simp only [hs, ite_false, val_bind, val_writeA, val_pure]
    refine ⟨by simp [hsz], fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, List.nodup_cons.2 ⟨hxn, h.nodupNew⟩, ?_, fun i => ?_, fun i => ?_⟩
    · change (L.stamp.setIfInBounds x L.gen).getD i L.gen ≤ L.gen
      rw [hget i hi]
      by_cases h1 : i = x
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]; exact h.le i hi
    · rw [hget i hi, List.mem_cons, ← h.new i hi]; split_ifs with h1 <;> simp [h1]
    · have h3 := h.old i hi
      rw [hget i hi]
      by_cases h1 : i = x
      · subst h1
        simp only [ite_true, Nat.le_add_right, true_iff]
        split_ifs with h2
        · exact h3.1 (by omega)
        · exact List.mem_cons_self
      · rw [ite_eq_right h1, h3]
        split_ifs with h2
        · rfl
        · rw [List.mem_cons]; simp [h1]
    · split_ifs with h2
      · exact h.nodupOld
      · refine List.nodup_cons.2 ⟨fun h1 => ?_, h.nodupOld⟩
        have := (h.old x hx).2 h1
        omega
    · rw [List.mem_cons, h.memNew, mem_touched_snoc]
      constructor
      · rintro (rfl | h1)
        · exact Or.inr ⟨hx, rfl⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨-, h1⟩)
        · exact Or.inr h1
        · exact Or.inl h1
    · rw [mem_touched_snoc, ← h.memOld]
      split_ifs with h2
      · refine ⟨Or.inl, fun h1 => h1.elim id ?_⟩
        rintro ⟨-, rfl⟩
        exact (h.old i hx).1 (by omega)
      · rw [List.mem_cons]
        constructor
        · rintro (rfl | h1)
          · exact Or.inr ⟨hx, rfl⟩
          · exact Or.inl h1
        · rintro (h1 | ⟨-, h1⟩)
          · exact Or.inr h1
          · exact Or.inl h1

theorem Lists.Inv.turn (h : L.Inv n ro rn) : L.turn.Inv n rn [] := by
  have hg : ∀ i < n, L.stamp.getD i (L.gen + 1) = L.stamp.getD i L.gen := fun i hi => by
    have := h.size
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨h.size, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, List.nodup_nil, h.nodupNew, fun i => ?_, h.memNew⟩
  · have := h.le i hi; simp only [Lists.turn, hg i hi]; omega
  · have := h.le i hi; simp only [Lists.turn, hg i hi, List.not_mem_nil, iff_false]; omega
  · have h1 := h.le i hi
    have h2 := h.new i hi
    simp only [Lists.turn, hg i hi]; rw [← h2]; omega
  · simp [Lists.turn, touched_nil]

theorem Lists.touch_cost (L : Lists) (x : ℕ) : (L.touch x).cost ≤ 1 := by
  unfold Lists.touch
  by_cases h : L.stamp.getD x L.gen = L.gen
  · simp only [h, ite_true, cost_pure, Nat.zero_le]
  · simp only [h, ite_false, cost_bind, cost_writeA, cost_pure, le_refl]

end RangeLIS.Corridor.Worst
