import RangeLIS.PaperText.XGapCouple
import RangeLIS.PaperText.XGapLay

/-!
# Insertions and deletions: the run on the list and the run on the array

`downs n G qs`: the requests to the array for the requests `qs` to the list.  **`gap_run`**: as long as the layout holds the list, the run of `gapV V n` on `qs` is the run of `V` on `downs n G qs`: right answers give right answers, there are at most `5 lg² n` assignments for an update (amortised) and one query for a query, and the steps of both runs differ by little.
**`gap_fixed`** is `GapStep`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)

variable {τ : Type} (V : Dyn τ Arr (ℕ × Option ℤ)) {ok : ℤ → Prop} {n : ℕ}

/-! ### Several assignments -/

theorem moves_run (rest : List (Op (ℕ × Option ℤ))) : ∀ (ms : Moves) (σ : V.State) (a : Arr), ∃ L, playOn V cellsW σ a (sends ms ++ rest) = L ++ playOn V cellsW (movesV V σ ms).val (opsApply a (ms.map readM)) rest ∧
    (∀ e ∈ L, e.op.isEdit = true) ∧ (editTimes L).length = ms.length ∧ (editTimes L).sum + ms.length + 1 = (movesV V σ ms).cost
  | [], σ, a => ⟨[], rfl, fun e he => by (cases he), rfl, rfl⟩
  | m :: ms, σ, a => by
    obtain ⟨L, h1, h2, h3, h4⟩ := moves_run rest ms (V.edit σ (readM m)).val (a.set (readM m).1 (readM m).2)
    refine ⟨⟨.edit (readM m), a, none, (V.edit σ (readM m)).cost⟩ :: L, ?_, ?_, ?_, ?_⟩
    · have e1 : playOn V cellsW σ a (sends (m :: ms) ++ rest) = ⟨.edit (readM m), a, none, (V.edit σ (readM m)).cost⟩ :: playOn V cellsW (V.edit σ (readM m)).val (a.set (readM m).1 (readM m).2) (sends ms ++ rest) := rfl
      have e2 : (movesV V σ (m :: ms)).val = (movesV V (V.edit σ (readM m)).val ms).val := rfl
      rw [e1, h1, e2]; rfl
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact h2 e he
    · rw [times_edit, List.length_cons, List.length_cons, h3]
    · have e3 : (movesV V σ (m :: ms)).cost = 1 + ((V.edit σ (readM m)).cost + (movesV V (V.edit σ (readM m)).val ms).cost) := by
        simp only [movesV, cost_bind, cost_tick, val_bind]
      rw [times_edit, List.sum_cons, List.length_cons, e3, ← h4]; omega

theorem right_append {α ε : Type} {W : World α ε} {L L' : List (Done α ε)} : AllRight W (L ++ L') → AllRight W L' := fun R e he => R e (List.mem_append_right _ he)

theorem asks_append {α ε : Type} {L L' : List (Done α ε)} {B : ℝ} : AsksLe (L ++ L') B → AsksLe L' B := fun R e he => R e (List.mem_append_right _ he)

theorem times_append {α ε : Type} (L L' : List (Done α ε)) : editTimes (L ++ L') = editTimes L ++ editTimes L' := by
  rw [editTimes, List.filter_append, List.map_append]; rfl

/-! ### The two runs -/

/-- What is compared: `L` is a run of `gapV V n` with `E` updates, `L'` the run of `V`. -/
structure GapRel (n : ℕ) (B : ℝ) (E : ℕ) (L : List (Done Arr Edit)) (L' : List (Done Arr (ℕ × Option ℤ))) : Prop where
  right : AllRight cellsW L' → AllRight (listW n) L
  number : (editTimes L).length = E
  sum : (editTimes L).sum ≤ (editTimes L').sum + 17 * (editTimes L').length + (4 * lg n + 6) * E
  asks : 0 ≤ B → AsksLe L' B → AsksLe L (B + 2 * lg n + 4)

theorem vals_after {xs : Arr} (h : Vals ok xs) {e : Edit} (he : ListOk ok (.edit e)) : Vals ok (e.after n xs) := by
  intro v hv
  cases e with
  | ins i c =>
    simp only [Edit.after] at hv
    split_ifs at hv
    · rcases List.eq_or_mem_of_mem_insertIdx hv with c | c
      · exact he v c.symm
      · exact h v c
    · exact h v hv
  | del i => exact h v (List.mem_of_mem_eraseIdx hv)
  | set i c => exact (List.mem_or_eq_of_mem_set hv).elim (h v) fun c => he v c.symm

theorem askV_val (G : GapSt) (σ : V.State) (l r : ℕ) : (((gapV V n).ask (G, σ) l r).val = match (gapRange G l r).val with
      | none => 0
      | some pq => (V.ask σ pq.1 pq.2).val) ∧ ((gapV V n).ask (G, σ) l r).cost = 1 + (gapRange G l r).cost + match (gapRange G l r).val with
      | none => 0
      | some pq => (V.ask σ pq.1 pq.2).cost := by
  simp only [gapV, val_bind, cost_bind, cost_tick]
  cases (gapRange G l r).val with
  | none => exact ⟨rfl, by simp only [cost_pure]; omega⟩
  | some pq => exact ⟨rfl, by dsimp only; omega⟩

theorem gap_run (B : ℝ) : ∀ (qs : List (Op Edit)) (G : GapSt) (σ : V.State) (xs : Arr), Holds n xs G → Vals ok xs → (∀ q ∈ qs, ListOk ok q) →
    GapRel n B (edits qs) (playOn (gapV V n) (listW n) (G, σ) xs qs) (playOn V cellsW σ (cellsOf G) (downs G qs)) ∧ (∀ q ∈ downs G qs, CellsOk ok (slotN n) q) ∧
      (downs G qs).length + credit n (layG G qs) ≤ credit n G + qs.length * (5 * lg n ^ 2 + 1) ∧
      (editTimes (playOn V cellsW σ (cellsOf G) (downs G qs))).length + credit n (layG G qs) ≤ credit n G + edits qs * (5 * lg n ^ 2)
  | [], G, σ, xs, _, _, _ => ⟨⟨fun _ _ he => by (cases he), rfl, Nat.zero_le _, fun _ _ _ he => by (cases he)⟩, fun _ hq => by (cases hq), by simp [downs, layG], by simp [downs, layG, edits, playOn, editTimes]⟩
  | .edit e :: qs, G, σ, xs, hG, hx, hq => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := editG_cells hG e
    have he := hq _ List.mem_cons_self
    have hx' := vals_after (n := n) hx he
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := gap_run B qs (editG G e).val.1 (movesV V σ (editG G e).val.2).val (e.after n xs) a1 hx' fun q h => hq q (List.mem_cons_of_mem _ h)
    obtain ⟨M, m1, m2, m3, m4⟩ := moves_run V (downs (editG G e).val.1 qs) (editG G e).val.2 σ (cellsOf G)
    rw [a2] at m1
    rw [List.length_map] at a5 a6
    have ed : edits (.edit e :: qs) = edits qs + 1 := rfl
    have ec : ((gapV V n).edit (G, σ) e).cost = 1 + ((editG G e).cost + (movesV V σ (editG G e).val.2).cost) := by
      simp only [gapV, cost_bind, cost_tick, cost_pure]; omega
    have el : playOn (gapV V n) (listW n) (G, σ) xs (.edit e :: qs) = ⟨.edit e, xs, none, ((gapV V n).edit (G, σ) e).cost⟩ :: playOn (gapV V n) (listW n) ((editG G e).val.1, (movesV V σ (editG G e).val.2).val) (e.after n xs) qs := rfl
    rw [downs, layG, m1, ed, el]
    refine ⟨⟨fun R => right_edit.2 (h1 (right_append R)), by rw [times_edit, List.length_cons, h2], ?_, fun hB R => asks_edit.2 (h4 hB (asks_append R))⟩, fun q hq => ?_, ?_, ?_⟩
    · rw [times_edit, List.sum_cons, times_append, List.sum_append, List.length_append, ec, m3]
      have : (4 * lg n + 6) * (edits qs + 1) = (4 * lg n + 6) * edits qs + (4 * lg n + 6) := by ring
      omega
    · rcases List.mem_append.1 hq with c | c
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 c
        obtain ⟨b1, b2⟩ := a3 _ (List.mem_map_of_mem hm)
        exact ⟨b1, fun v hv => hx' v (b2 v hv)⟩
      · exact h5 q c
    · rw [List.length_append, sends, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · rw [times_append, List.length_append, m3, Nat.add_mul, Nat.one_mul]; omega
  | .ask l r :: qs, G, σ, xs, hG, hx, hq => by
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := gap_run B qs G σ xs hG hx fun q h => hq q (List.mem_cons_of_mem _ h)
    obtain ⟨a1, a2⟩ := rangeG_cells hG l r
    obtain ⟨b1, b2⟩ := askV_val (n := n) V G σ l r
    have ed : edits (.ask l r :: qs) = edits qs := rfl
    have a2' : ((gapRange G l r).cost : ℝ) ≤ 2 * lg n + 3 := by exact_mod_cast a2
    have el : playOn (gapV V n) (listW n) (G, σ) xs (.ask l r :: qs) = ⟨.ask l r, xs, some ((gapV V n).ask (G, σ) l r).val, ((gapV V n).ask (G, σ) l r).cost⟩ :: playOn (gapV V n) (listW n) (G, σ) xs qs := rfl
    rw [downs, layG, ed, el, List.length_cons, Nat.add_mul, Nat.one_mul, asks]
    rcases a1 with ⟨c1, c2⟩ | ⟨p, q, c1, c2, c3, c4⟩
    · rw [c1] at b1 b2 ⊢
      rw [List.nil_append]
      refine ⟨⟨fun R => right_ask.2 ⟨?_, h1 R⟩, by rw [times_ask]; exact h2, by rw [times_ask]; exact h3, fun hB R => asks_ask.2 ⟨?_, h4 hB R⟩⟩, h5, by omega, h7⟩
      · rw [b1]; exact congrArg some c2.symm
      · rw [b2]; push_cast; linarith
    · rw [c1] at b1 b2 ⊢
      rw [List.cons_append, List.nil_append]
      refine ⟨⟨fun R => ?_, by rw [times_ask]; exact h2, by rw [times_ask]; exact h3, fun hB R => ?_⟩, fun q' hq' => ?_, by rw [List.length_cons]; omega, h7⟩
      · obtain ⟨R1, R2⟩ := right_ask.1 (playOn_ask (V := V) ▸ R)
        refine right_ask.2 ⟨?_, h1 R2⟩
        rw [b1, R1]; exact congrArg some c4
      · obtain ⟨R1, R2⟩ := asks_ask.1 (playOn_ask (V := V) ▸ R)
        refine asks_ask.2 ⟨?_, h4 hB R2⟩
        rw [b2]; push_cast; linarith
      · rcases List.mem_cons.1 hq' with rfl | c
        · exact ⟨c2, c3⟩
        · exact h5 q' c

end RangeLIS.PaperText.XGap
