module

public import RangeLIS.Corridor.WrapDefs

/-!
# The wrapper: what the state is after any assignments

`Inv E s rs W`: the state `W` was made from the snapshot `s` and has seen the assignments `rs` since. `run_inv`: with the period `E` the
snapshot after `ops` is the array after the first `snapAt E ops` of them. `patch`: the snapshot with the listed cells replaced by their present
contents is the current array.
-/

@[expose] public section

namespace RangeLIS.Corridor.Wrap

open Steps

/-! ### Arrays -/

theorem length_ops (a : Arr) (ops : List (ℕ × Option ℤ)) : (opsApply a ops).length = a.length := length_opsApply a ops

theorem ops_append (a : Arr) (o o' : List (ℕ × Option ℤ)) : opsApply a (o ++ o') = opsApply (opsApply a o) o' := by
  simp [opsApply, List.foldl_append]

theorem ops_snoc (a : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    opsApply a (ops ++ [(x, v)]) = (opsApply a ops).set x v := ops_append a ops [(x, v)]

/-- A cell that is not assigned keeps its content. -/
theorem ops_other (i : ℕ) : ∀ (ops : List (ℕ × Option ℤ)) (a : Arr), i ∉ ops.map Prod.fst → (opsApply a ops)[i]? = a[i]?
  | [], _, _ => rfl
  | o :: ops, a, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    refine (ops_other i ops (a.set o.1 o.2) h.2).trans ?_
    rw [List.getElem?_set_ne fun e => h.1 e.symm]

/-- The cells of `D` get the contents `f`. -/
theorem ops_look (f : ℕ → Option ℤ) (i : ℕ) : ∀ (D : List ℕ) (a : Arr), i < a.length →
    (opsApply a (D.map fun x => (x, f x)))[i]? = if i ∈ D then some (f i) else a[i]?
  | [], a, _ => by simp [opsApply]
  | x :: D, a, h => by
    have ih := ops_look f i D (a.set x (f x)) (by simpa using h)
    refine Eq.trans (by rfl) (ih.trans ?_)
    by_cases h1 : i ∈ D
    · simp [h1]
    · by_cases h2 : x = i
      · subst h2; simp [h]
      · simp [h1, h2, Ne.symm h2]

/-- If two arrays agree outside `D`, the first one with the cells of `D` replaced is the second one. -/
theorem patch (a b : Arr) (h : b.length = a.length) (D : List ℕ) (hD : ∀ i < a.length, i ∉ D → a[i]? = b[i]?) :
    opsApply a (D.map fun x => (x, b.toArray.getD x none)) = b := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < a.length
  · rw [ops_look _ _ _ _ hi]
    split_ifs with h1
    · simp [h, hi]
    · exact hD i hi h1
  · rw [List.getElem?_eq_none (by rw [length_ops]; omega), List.getElem?_eq_none (by omega)]

/-! ### Marks -/

theorem noMarks_val (n : ℕ) : (noMarks n).val = (List.replicate n false).toArray := rfl

theorem noMarks_cost (n : ℕ) : (noMarks n).cost = 2 * (n + 1) := by
  simp only [noMarks, cost_bind, cost_replicateL, val_replicateL, cost_toArrayL, List.length_replicate]; omega

/-! ### Touched cells -/

theorem touched_nil (n : ℕ) : touched n [] = ∅ := rfl

theorem mem_touched {n i : ℕ} {rs : List (ℕ × Option ℤ)} : i ∈ touched n rs ↔ i < n ∧ i ∈ rs.map Prod.fst := by
  simp only [touched, Finset.mem_filter, List.mem_toFinset]; exact and_comm

theorem card_touched_le (n : ℕ) (rs : List (ℕ × Option ℤ)) : (touched n rs).card ≤ rs.length :=
  (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (List.length_map _).le)

theorem card_touched_le' (n : ℕ) (rs : List (ℕ × Option ℤ)) : (touched n rs).card ≤ n := by
  have h : touched n rs ⊆ Finset.range n := fun i hi => Finset.mem_range.2 (mem_touched.1 hi).1
  simpa using Finset.card_le_card h

/-! ### The invariant -/

variable {S : SnapAlg} {per : ℕ → Steps ℕ} {n E : ℕ}

/-- `W` was made from the snapshot `s` and has seen the assignments `rs` since. -/
structure Inv (E : ℕ) (s : Arr) (rs : List (ℕ × Option ℤ)) (W : State S) : Prop where
  inst : W.inst = (S.build s).val
  arr : W.arr = (opsApply s rs).toArray
  size : W.mark.size = s.length
  mark : ∀ i < s.length, W.mark.getD i true = true ↔ i ∈ W.dirty
  nodup : W.dirty.Nodup
  mem : ∀ i, i ∈ W.dirty ↔ i ∈ touched s.length rs
  period : W.period = E
  age : W.age = rs.length
  lt : rs.length < E

/-- The state that is made anew from the array `s`. -/
theorem inv_fresh (s : Arr) (hE : 1 ≤ E) :
    Inv E s [] (⟨(S.build s).val, s.toArray, (List.replicate s.length false).toArray, [], E, 0⟩ : State S) where
  inst := rfl
  arr := rfl
  size := by simp
  mark := fun i hi => by simp [hi]
  nodup := List.nodup_nil
  mem := fun i => by simp [touched_nil]
  period := rfl
  age := rfl
  lt := hE

theorem inv_build (a : Arr) (hE : 1 ≤ E) (hp : (per a.length).val = E) : Inv E a [] (build S per a).val := by
  have := inv_fresh (S := S) a hE
  simpa [build, noMarks_val, hp] using this

/-- No new snapshot: one more assignment has been seen. -/
theorem inv_keep {s : Arr} {rs : List (ℕ × Option ℤ)} {W : State S} (h : Inv E s rs W) (x : ℕ) (v : Option ℤ)
    (hc : rs.length + 1 < E) : Inv E s (rs ++ [(x, v)]) (assign S W x v).val := by
  have hA : W.arr.setIfInBounds x v = (opsApply s (rs ++ [(x, v)])).toArray := by rw [h.arr, ops_snoc]; simp
  have hc' : W.age + 1 < W.period := by rw [h.age, h.period]; exact hc
  have hT : ∀ i, i ∈ touched s.length (rs ++ [(x, v)]) ↔ i ∈ touched s.length rs ∨ (i < s.length ∧ i = x) := by
    intro i; simp only [mem_touched, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]; tauto
  unfold assign
  simp only [hc', ite_true, val_bind, val_writeA, hA]
  by_cases hm : W.mark.getD x true = true
  · simp only [hm, ite_true, val_pure]
    refine ⟨h.inst, rfl, h.size, h.mark, h.nodup, fun i => ?_, h.period, by simp [h.age], by simpa using hc⟩
    rw [h.mem, hT]
    refine ⟨Or.inl, fun h1 => h1.elim id ?_⟩
    rintro ⟨h2, rfl⟩
    exact (h.mem i).1 ((h.mark i h2).1 hm)
  · have hx : x < s.length := by
      by_contra h1
      exact hm (by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [h.size]; omega)]; rfl)
    simp only [hm, Bool.false_eq_true, ite_false, val_bind, val_writeA, val_pure]
    refine ⟨h.inst, rfl, by simp [h.size], fun i hi => ?_, List.nodup_cons.2 ⟨fun h1 => hm ((h.mark x hx).2 h1), h.nodup⟩,
      fun i => ?_, h.period, by simp [h.age], by simpa using hc⟩
    · have h3 := h.mark i hi
      have h4 := h.size
      rw [Array.getD_eq_getD_getElem?] at h3 ⊢
      rw [Array.getElem?_setIfInBounds, List.mem_cons, ← h3]
      by_cases h2 : x = i
      · subst h2; simp [h4, hx]
      · simp [h2, Ne.symm h2]
    · rw [List.mem_cons, h.mem, hT]
      constructor
      · rintro (rfl | h1)
        · exact Or.inr ⟨hx, rfl⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨-, h1⟩)
        · exact Or.inr h1
        · exact Or.inl h1

/-- A new snapshot. -/
theorem inv_renew {s : Arr} {rs : List (ℕ × Option ℤ)} {W : State S} (h : Inv E s rs W) (x : ℕ) (v : Option ℤ)
    (hc : ¬ rs.length + 1 < E) : Inv E (opsApply s (rs ++ [(x, v)])) [] (assign S W x v).val := by
  have hA : W.arr.setIfInBounds x v = (opsApply s (rs ++ [(x, v)])).toArray := by rw [h.arr, ops_snoc]; simp
  have hc' : ¬ W.age + 1 < W.period := by rw [h.age, h.period]; exact hc
  have := inv_fresh (S := S) (opsApply s (rs ++ [(x, v)])) (Nat.one_le_of_lt h.lt)
  unfold assign
  simp only [hc', ite_false, val_bind, val_writeA, hA, val_pure, Renew.cells_all, noMarks_val]
  rw [h.period]
  simpa using this

/-! ### The run -/

theorem run_snoc (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    run S per a₀ (ops ++ [o]) = (assign S (run S per a₀ ops) o.1 o.2).val := by simp [run, List.foldl_append]

/-- `m + 1` against the period: either `m` and `m + 1` have the same snapshot, or `m + 1` is a multiple of `E`. -/
theorem period_step (hE : 1 ≤ E) (m : ℕ) :
    (m % E + 1 < E ∧ (m + 1) / E = m / E ∧ (m + 1) % E = m % E + 1) ∨
      (¬ m % E + 1 < E ∧ (m + 1) / E = m / E + 1 ∧ (m + 1) % E = 0) := by
  have h1 := Nat.div_add_mod m E
  have h2 := Nat.mod_lt m hE
  by_cases h : m % E + 1 < E
  · refine Or.inl ⟨h, ?_⟩
    rw [Nat.div_mod_unique hE]
    exact ⟨by omega, h⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [Nat.div_mod_unique hE]
    exact ⟨by rw [Nat.mul_add]; omega, hE⟩

theorem length_drop_snapAt (E : ℕ) (ops : List (ℕ × Option ℤ)) : (ops.drop (snapAt E ops)).length = ops.length % E := by
  have h1 := Nat.div_add_mod ops.length E
  rw [List.length_drop, snapAt, Nat.mul_comm]; omega

/-- **The state after `ops`.** -/
theorem run_inv (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ops : List (ℕ × Option ℤ)) :
    Inv E (opsApply a₀ (ops.take (snapAt E ops))) (ops.drop (snapAt E ops)) (run S per a₀ ops) := by
  induction ops using List.reverseRecOn with
  | nil => simpa [snapAt, opsApply, run] using inv_build (S := S) a₀ hE hp
  | append_singleton ops o ih =>
    have hl := length_drop_snapAt E ops
    have hs : snapAt E ops ≤ ops.length := Nat.div_mul_le_self _ _
    rw [run_snoc]
    rcases period_step hE ops.length with ⟨h1, h2, -⟩ | ⟨h1, h2, h3⟩
    · have e : snapAt E (ops ++ [o]) = snapAt E ops := by simp [snapAt, h2]
      rw [e, List.take_append_of_le_length hs, List.drop_append_of_le_length hs]
      exact inv_keep ih o.1 o.2 (by rw [hl]; exact h1)
    · have e : snapAt E (ops ++ [o]) = (ops ++ [o]).length := by
        have := Nat.div_add_mod (ops ++ [o]).length E
        simp only [snapAt, List.length_append, List.length_singleton] at this ⊢
        rw [h3, Nat.mul_comm] at this; exact this
      have := inv_renew ih o.1 o.2 (by rw [hl]; exact h1)
      rw [← ops_append, ← List.append_assoc, List.take_append_drop] at this
      rw [e, List.take_length, List.drop_length]
      exact this

end RangeLIS.Corridor.Wrap
