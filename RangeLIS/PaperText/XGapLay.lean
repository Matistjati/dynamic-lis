import RangeLIS.PaperText.XGapSet

/-!
# A list of places in an array with gaps: the theorems

For lists of at most `n` places (`XGapLayDefs.lean`), with the numbers `slotS n`, `slotH n` of the library.  `Holds n xs G`: the layout `G` holds the list `xs`.  `cellsOf G`: the array of cells, `slotN n ≤ 12 n` of them.

* **`editG_cells`**: one operation: the new layout holds the new list; the assignments turn the old array into the new one; they go to cells of the array and bring only values of the new list; there are at most `5 lg² n` of them, amortised (`credit`, which is 0 at the start), and never more than `slotN n`.  `setG_one`: `set` makes at most one.
* **`rangeG_cells`**: the cells of a query, with the same `LIS`.
* **`startG_spec`**: the start.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap SqrtIndel
open RangeLIS.PivotAlg (lg)

variable {n s j : ℕ} {xs : Arr} {G : GapSt}

/-! ### What the changes of slots are -/

theorem wr_facts (new : Arr) : ∀ (off : ℕ), ∀ m ∈ wr off new, m.1 < off + new.length ∧ m.2 ∈ new := by
  induction new with
  | nil => intro off m hm; cases hm
  | cons c cs ih =>
    intro off m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨by simp, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih (off + 1) m hm
      exact ⟨by rw [List.length_cons]; omega, List.mem_cons_of_mem _ h2⟩

theorem turns_facts {S S' : Arr} {ws : Moves} (h : Turns 0 S S' ws) : (∀ m ∈ ws, m.1 < S'.length ∧ m.2 ∈ S') ∧ ws.length ≤ S'.length := by
  obtain ⟨A, old, new, B, rfl, rfl, h3, rfl⟩ := h
  refine ⟨fun m hm => ?_, by simp; omega⟩
  obtain ⟨h1, h2⟩ := wr_facts new _ m hm
  exact ⟨by simp; omega, by simp [h2]⟩

theorem turns_none (S : Arr) : Turns 0 S S [] := ⟨S, [], [], [], by simp, by simp, rfl, rfl⟩

/-- One operation of the library as a change of one part of the slots. -/
theorem gapStep_turns {H : ℕ} {ys : List ℤ} (hf : Fits n s H) (h : GInv n s H ys G) (o : SqrtIndel.Op) : Turns 0 (slots s G.lay) (slots s (gapStep G o).val.1.lay) (gapStep G o).val.2 := by
  have hc := h.cnt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | ins i y =>
    simp only [gapStep, h1, h2, h3, h4, hc]
    by_cases hi : ys.length < n ∧ i ≤ ys.length
    · obtain ⟨-, -, -, a4, -⟩ := insLay_spec y 0 i h5 (by omega) (by rw [hc]; exact hi.1.trans_le hf.cap)
      rw [ite_eq_left hi]; exact a4
    · rw [ite_eq_right hi]; exact turns_none _
  | del i =>
    simp only [gapStep, h1, h2, h3, h4, hc]
    by_cases hi : i < ys.length
    · obtain ⟨-, -, -, a4, -⟩ := delLay_spec 0 i h5 (by omega)
      rw [ite_eq_left hi]; exact a4
    · rw [ite_eq_right hi]; exact turns_none _

/-! ### One operation -/

/-- The layout `G` holds the list `xs` of at most `n` places. -/
def Holds (n : ℕ) (xs : Arr) (G : GapSt) : Prop := GInv n (slotS n) (slotH n) (xs.map code) G

/-- The array of cells. -/
def cellsOf (G : GapSt) : Arr := (slots G.s G.lay).map cell

/-- What is saved for the next time that a part of the list is spread. -/
def credit (n : ℕ) (G : GapSt) : ℕ := 2 * slotS n * pot (slotS n) (slotH n) G.lay

theorem Holds.length_cells (h : Holds n xs G) : (cellsOf G).length = slotN n := by
  rw [cellsOf, List.length_map, h.s_eq]; exact slotLen h

theorem Holds.vals_cells (h : Holds n xs G) : vals (cellsOf G) = vals xs := by
  rw [cellsOf, vals_cell, vals_slots, h.elems_eq, decode_codes]

theorem Holds.mem_cells (h : Holds n xs G) {v : ℤ} (hv : some v ∈ cellsOf G) : some v ∈ xs := by
  rw [← mem_vals, h.vals_cells, mem_vals] at hv; exact hv

theorem Holds.len_le (h : Holds n xs G) : xs.length ≤ n := by have := h.len; rwa [List.length_map] at this

/-- The operation on the codes. -/
theorem editG_codes (h : Holds n xs G) (e : Edit) : let R := editG G e
    Holds n (e.after n xs) R.val.1 ∧ Turns 0 (slots (slotS n) G.lay) (slots (slotS n) R.val.1.lay) R.val.2 ∧ R.val.2.length + credit n R.val.1 ≤ credit n G + 5 * lg n ^ 2 ∧
      R.cost ≤ 16 * R.val.2.length + 4 * lg n + 4 := by
  have p := perOp_le n
  have hH := slotH_le n
  cases e with
  | ins i c =>
    obtain ⟨a1, -, a3, a4⟩ := gapStep_spec (fits n) h (.ins i (code c))
    have a2 := gapStep_turns (fits n) h (.ins i (code c))
    simp only [editG, val_bind, cost_bind, cost_tick]
    refine ⟨?_, a2, by unfold credit; omega, by omega⟩
    rw [Holds]
    convert a1 using 1
    simp only [Edit.after, applyOp, List.length_map]
    split_ifs
    · exact List.map_insertIdx ..
    · rfl
  | del i =>
    obtain ⟨a1, -, a3, a4⟩ := gapStep_spec (fits n) h (.del i)
    have a2 := gapStep_turns (fits n) h (.del i)
    simp only [editG, val_bind, cost_bind, cost_tick]
    refine ⟨?_, a2, by unfold credit; omega, by omega⟩
    rw [Holds]
    convert a1 using 1
    exact (List.eraseIdx_map ..).symm
  | set i c =>
    have hc := h.cnt
    have same : Holds n xs G := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [List.length_map] at hc h7
    simp only [editG, val_bind, cost_bind, cost_tick, hc]
    by_cases hi : i < xs.length
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setLay_spec (code c) 0 i h5 (by omega)
      rw [ite_eq_left hi]
      simp only [h2, h4, val_bind, val_pure, cost_bind, cost_pure, List.length_cons, List.length_nil]
      refine ⟨⟨h1, rfl, h3, rfl, a1, ?_, by rw [List.length_map]; simpa [Edit.after] using h7⟩, a4, ?_, ?_⟩
      · rw [a2, h6]; exact List.map_set.symm
      · unfold credit; dsimp only; rw [a5]
        have := two_le_lg n
        nlinarith
      · have : slotS n = 2 * lg n := rfl
        omega
    · rw [ite_eq_right hi]
      simp only [val_pure, cost_pure, List.length_nil]
      refine ⟨?_, turns_none _, by omega, by omega⟩
      rwa [Edit.after, List.set_eq_of_length_le (by omega)]

theorem opsApply_map (f : Option ℤ → Option ℤ) (ws : Moves) : ∀ S : Arr, opsApply (S.map f) (ws.map fun m => (m.1, f m.2)) = (opsApply S ws).map f := by
  induction ws with
  | nil => intro S; rfl
  | cons m ws ih =>
    intro S
    have := ih (S.set m.1 m.2)
    rw [List.map_set] at this
    exact this

/-- **One operation, for the array of cells.** -/
theorem editG_cells (h : Holds n xs G) (e : Edit) : let R := editG G e; let ms := R.val.2.map readM
    Holds n (e.after n xs) R.val.1 ∧ opsApply (cellsOf G) ms = cellsOf R.val.1 ∧ (∀ m ∈ ms, m.1 < slotN n ∧ ∀ v, m.2 = some v → some v ∈ e.after n xs) ∧ ms.length ≤ slotN n ∧
      ms.length + credit n R.val.1 ≤ credit n G + 5 * lg n ^ 2 ∧ R.cost ≤ 16 * ms.length + 4 * lg n + 4 := by
  obtain ⟨a1, a2, a3, a4⟩ := editG_codes h e
  obtain ⟨b1, b2⟩ := turns_facts a2
  have len : (slots (slotS n) (editG G e).val.1.lay).length = slotN n := slotLen a1
  rw [len] at b1 b2
  dsimp only
  rw [List.length_map]
  refine ⟨a1, ?_, fun m hm => ?_, b2, a3, a4⟩
  · rw [cellsOf, cellsOf, h.s_eq, a1.s_eq, ← a2.apply]; exact opsApply_map cell _ _
  · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hm
    obtain ⟨c1, c2⟩ := b1 m hm'
    refine ⟨c1, fun v hv => a1.mem_cells ?_⟩
    rw [cellsOf, a1.s_eq]
    exact List.mem_map.2 ⟨m.2, c2, hv⟩

/-- **An assignment to a place, or emptying it, is at most one assignment.** -/
theorem setG_one (G : GapSt) (i : ℕ) (c : Option ℤ) : (editG G (.set i c)).val.2.length ≤ 1 := by
  simp only [editG, val_bind, val_ite]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-! ### Queries -/

/-- The slots for the places `l..r` hold exactly the elements number `l..r`: `gapRange_spec` of the library with the elements in place of their `LIS`. -/
theorem gapRange_elems {H : ℕ} {ys : List ℤ} (h : GInv n s H ys G) (l r : ℕ) :
    ((gapRange G l r).val = none ∧ ¬(l ≤ r ∧ l < ys.length) ∨ ∃ p q, (gapRange G l r).val = some (p, q) ∧ p ≤ q ∧
      q < (slots s G.lay).length ∧ vals (seg (slots s G.lay) p (q + 1)) = (ys.take (r + 1)).drop l ∧ (l = r → p = q) ∧ (l < r → r < ys.length → p < q)) ∧
      (gapRange G l r).cost ≤ 2 * H + 3 := by
  have hc := h.cnt
  have hcost := (gapRange_spec h l r).2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, hcost⟩
  simp only [gapRange, hc, h2, h4]
  by_cases hl : l ≤ r ∧ l < ys.length
  swap
  · rw [ite_eq_right hl]; exact Or.inl ⟨rfl, hl⟩
  rw [ite_eq_left hl]
  obtain ⟨⟨A, x, B, a1, a2, a3⟩, -⟩ := findLay_spec 0 l h5 (by omega)
  obtain ⟨⟨A', x', B', b1, b2, b3⟩, -⟩ := findLay_spec 0 (min r (ys.length - 1)) h5 (by omega)
  simp only [val_bind, val_pure, a3, b3, Nat.zero_add]
  set S := slots s G.lay
  set r' := min r (ys.length - 1) with hr'
  rw [h6] at a2 b2
  have hS : vals S = ys := by rw [← h6]; exact vals_slots s G.lay
  have e1 : S.take A.length = A := by rw [a1]; simp
  have e2 : S.take (A'.length + 1) = A' ++ [some x'] := by
    rw [b1, List.take_append, List.take_of_length_le (by omega)]; simp
  have e3 : vals (S.take (A'.length + 1)) = ys.take (r + 1) := by
    have h8 : ys = ys.take r' ++ x' :: vals B' := by
      conv_lhs => rw [← hS, b1, Gap.vals_append, b2]
      rfl
    have h9 : (ys.take r').length = r' := by simp; omega
    have h10 : ys.take (r' + 1) = ys.take (r + 1) := by
      rcases Nat.lt_or_ge r ys.length with h8 | h8
      · rw [show r' = r by omega]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [← h10, e2, Gap.vals_append, b2]
    conv_rhs => rw [h8, List.take_append, List.take_of_length_le (by omega), h9]
    simp [vals]
  have hpq : A.length ≤ A'.length := by
    by_contra hlt
    have h8 : S.take (A'.length + 1) = (S.take A.length).take (A'.length + 1) := by
      rw [List.take_take, min_eq_left (by omega)]
    have h9 : (vals (S.take (A'.length + 1))).length ≤ (vals A).length := by
      rw [h8, e1]; exact ((List.take_sublist _ _).filterMap id).length_le
    rw [e3, a2, List.length_take, List.length_take] at h9
    omega
  have e4 : S.take A'.length = A' := by rw [b1]; simp
  refine Or.inr ⟨A.length, A'.length, rfl, hpq, by rw [b1]; simp, ?_, fun c => ?_, fun c c' => ?_⟩
  rotate_left
  · have : r' = l := by omega
    rw [this] at b3; omega
  · rcases Nat.lt_or_eq_of_le hpq with d | d
    · exact d
    · have : (vals A).length = (vals A').length := by rw [← e1, d, e4]
      rw [a2, b2, List.length_take, List.length_take] at this
      omega
  have h8 : S.take (A'.length + 1) = A ++ seg S A.length (A'.length + 1) := by
    rw [seg]
    conv_lhs => rw [← List.take_append_drop A.length (S.take (A'.length + 1)), List.take_take, min_eq_left (by omega), e1]
  have h9 : ys.take (r + 1) = ys.take l ++ vals (seg S A.length (A'.length + 1)) := by rw [← e3, h8, Gap.vals_append, a2]
  have h10 : (ys.take l).length = l := by simp; omega
  rw [h9, List.drop_append, h10, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le h10.le, List.nil_append]

/-- **The cells for a query**: `none` if no place is asked for, and then the right answer is 0. -/
theorem rangeG_cells (h : Holds n xs G) (l r : ℕ) :
    ((gapRange G l r).val = none ∧ rangeLis xs l r = 0 ∨ ∃ p q, (gapRange G l r).val = some (p, q) ∧ p ≤ q ∧ q < slotN n ∧
      rangeLis (cellsOf G) p q = rangeLis xs l r) ∧ (gapRange G l r).cost ≤ 2 * lg n + 3 := by
  obtain ⟨h1, h2⟩ := gapRange_elems h l r
  refine ⟨?_, h2.trans (by have := slotH_le n; omega)⟩
  rcases h1 with ⟨a1, a2⟩ | ⟨p, q, a1, a2, a3, a4, -⟩
  · refine Or.inl ⟨a1, ?_⟩
    rw [List.length_map] at a2
    rw [rangeLis, seg, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; rfl
  · refine Or.inr ⟨p, q, a1, a2, by rwa [slotLen h] at a3, ?_⟩
    rw [rangeLis, rangeLis, cellsOf, h.s_eq, seg, ← List.map_take, ← List.map_drop]
    rw [seg] at a4
    rw [vals_cell, a4, ← List.map_take, ← List.map_drop, decode_codes, seg]

/-! ### The start, and the size -/

theorem startG_val (n : ℕ) (xs : Arr) : (startG n xs).val = start n (xs.map code) := by
  simp only [startG, val_bind, val_mapL, gapStart_val]

/-- **The start**: the layout holds the list, `cellsG` gives its cells, nothing is saved yet, and both together take `O(n)`. -/
theorem startG_spec (hn : 1 ≤ n) (hx : xs.length ≤ n) : let G := (startG n xs).val
    Holds n xs G ∧ (cellsG G).val = cellsOf G ∧ credit n G = 0 ∧ (startG n xs).cost + (cellsG G).cost ≤ 130 * n := by
  have hx' : (xs.map code).length ≤ n := by rwa [List.length_map]
  have h0 : Holds n xs (startG n xs).val := by rw [startG_val]; exact start_inv hx'
  have h1 : (cellsLay (slotS n) (start n (xs.map code)).lay []).val = slots (slotS n) (start n (xs.map code)).lay := cells_start hx'
  have h2 := prep_le hx'
  have h3 := slotN_le' hn
  have h4 : (slots (slotS n) (start n (xs.map code)).lay).length = slotN n := slotLen (start_inv hx')
  refine ⟨h0, ?_, ?_, ?_⟩
  · simp only [cellsG, val_bind, val_mapL, cellsOf, startG_val, start_s, h1]
  · rw [credit, startG_val, show pot (slotS n) (slotH n) (start n (xs.map code)).lay = 0 from (gapBuild_spec (fits n) hx').2.1, Nat.mul_zero]
  · simp only [cellsG, startG, val_bind, cost_bind, cost_tick, val_mapL, cost_mapL, gapStart_val, start_s, h1, h4]
    omega

/-- The words of the tree. -/
theorem Holds.words_le (hn : 1 ≤ n) (h : Holds n xs G) : G.lay.cells ≤ 25 * n := by
  have h2 := cells_le h.good
  have h3 := h.cnt
  have h4 := h.len
  have h5 : 4 * 2 ^ slotH n ≤ slotN n := Nat.mul_le_mul_right _ (by have := two_le_lg n; unfold slotS; omega)
  have h6 := slotN_le' hn
  omega

end RangeLIS.PaperText.XGap
