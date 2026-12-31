import RangeLIS.PaperText.XGapMain

/-!
# Every single assignment to a place; insertions and deletions by themselves

**`gap_single`**: if every single assignment to the array takes at most `U` steps, then in the list every single `set` (assign, empty) takes at most `U + 4 lg n + 23`, and the insertions and deletions alone at most `5 lg² n (U + 17) + 4 lg n + 6` each, amortised.  "To assign to a place or to empty it is one assignment to one position."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)

/-- Every single update of the run takes at most `U` steps. -/
def EditsLe {α ε : Type} (L : List (Done α ε)) (U : ℝ) : Prop := ∀ e ∈ L, e.op.isEdit = true → (e.steps : ℝ) ≤ U

/-- Every single assignment to a place, or emptying, takes at most `U` steps. -/
def SetsLe (L : List (Done Arr Edit)) (U : ℝ) : Prop := ∀ e ∈ L, ∀ i c, e.op = .edit (.set i c) → (e.steps : ℝ) ≤ U

theorem sum_edits {α ε : Type} {U : ℝ} : ∀ {L : List (Done α ε)}, EditsLe L U → ((editTimes L).sum : ℝ) ≤ (editTimes L).length * U
  | [], _ => by simp [editTimes]
  | ⟨.edit e, a, x, s⟩ :: L, h => by
    have h1 := h _ List.mem_cons_self rfl
    have h2 := sum_edits (L := L) fun d hd => h d (List.mem_cons_of_mem _ hd)
    rw [times_edit, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]; linarith
  | ⟨.ask l r, a, x, s⟩ :: L, h => by
    rw [times_ask]; exact sum_edits (L := L) fun d hd => h d (List.mem_cons_of_mem _ hd)

variable {n : ℕ} {xs : Arr} {G : GapSt}

/-- `set` saves nothing and uses nothing: all numbers in the nodes stay. -/
theorem set_credit (h : Holds n xs G) (i : ℕ) (c : Option ℤ) : credit n (editG G (.set i c)).val.1 = credit n G := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [editG, val_bind]
  by_cases hi : i < G.lay.cnt
  · obtain ⟨-, -, -, -, a5, -⟩ := setLay_spec (code c) 0 i h5 hi
    rw [ite_eq_left hi]
    simp only [h2, h4, val_bind, val_pure, credit, a5]
  · rw [ite_eq_right hi]; rfl

variable {τ : Type} (V : Dyn τ Arr (ℕ × Option ℤ)) {ok : ℤ → Prop}

theorem gap_single {U : ℝ} (hU : 0 ≤ U) : ∀ (qs : List (Op Edit)) (G : GapSt) (σ : V.State) (xs : Arr), Holds n xs G → EditsLe (playOn V cellsW σ (cellsOf G) (downs G qs)) U →
    let L := playOn (gapV V n) (listW n) (G, σ) xs qs
    SetsLe L (U + 4 * lg n + 23) ∧ ((moveTimes L).sum : ℝ) + (U + 17) * credit n (layG G qs) ≤ (U + 17) * credit n G + (moveTimes L).length * (5 * lg n ^ 2 * (U + 17) + 4 * lg n + 6)
  | [], G, σ, xs, _, _ => ⟨fun _ he => by (cases he), by simp [layG, moveTimes, playOn]⟩
  | .ask l r :: qs, G, σ, xs, hG, hs => by
    have hs' : EditsLe (playOn V cellsW σ (cellsOf G) (downs G qs)) U := by
      rw [downs, asks] at hs
      cases k : (gapRange G l r).val with
      | none => rw [k] at hs; exact hs
      | some pq => rw [k] at hs; exact fun e he => hs e (List.mem_cons_of_mem _ he)
    obtain ⟨h1, h2⟩ := gap_single hU qs G σ xs hG hs'
    refine ⟨fun e he i c hc => ?_, h2⟩
    rcases List.mem_cons.1 he with rfl | he
    · cases hc
    · exact h1 e he i c hc
  | .edit e :: qs, G, σ, xs, hG, hs => by
    obtain ⟨a1, a2, -, -, a5, a6⟩ := editG_cells hG e
    obtain ⟨M, m1, m2, m3, m4⟩ := moves_run V (downs (editG G e).val.1 qs) (editG G e).val.2 σ (cellsOf G)
    rw [a2] at m1
    rw [List.length_map] at a5 a6
    rw [downs, m1] at hs
    obtain ⟨h1, h2⟩ := gap_single hU qs (editG G e).val.1 (movesV V σ (editG G e).val.2).val (e.after n xs) a1 fun d hd => hs d (List.mem_append_right _ hd)
    have ec : ((gapV V n).edit (G, σ) e).cost = 1 + ((editG G e).cost + (movesV V σ (editG G e).val.2).cost) := by
      simp only [gapV, cost_bind, cost_tick, cost_pure]; omega
    have m5 := sum_edits (L := M) (U := U) fun d hd => hs d (List.mem_append_left _ hd)
    rw [m3] at m5
    -- the steps of this one update
    have one : (((gapV V n).edit (G, σ) e).cost : ℝ) ≤ (editG G e).val.2.length * (U + 17) + 4 * lg n + 6 := by
      have : ((gapV V n).edit (G, σ) e).cost ≤ (editTimes M).sum + 17 * (editG G e).val.2.length + 4 * lg n + 6 := by omega
      have : (((gapV V n).edit (G, σ) e).cost : ℝ) ≤ (editTimes M).sum + 17 * (editG G e).val.2.length + 4 * lg n + 6 := by exact_mod_cast this
      linarith
    have el : playOn (gapV V n) (listW n) (G, σ) xs (.edit e :: qs) = ⟨.edit e, xs, none, ((gapV V n).edit (G, σ) e).cost⟩ :: playOn (gapV V n) (listW n) ((editG G e).val.1, (movesV V σ (editG G e).val.2).val) (e.after n xs) qs := rfl
    rw [el, layG]
    cases k : e.moves with
    | true =>
      have et : moveTimes (⟨.edit e, xs, none, ((gapV V n).edit (G, σ) e).cost⟩ :: playOn (gapV V n) (listW n) ((editG G e).val.1, (movesV V σ (editG G e).val.2).val) (e.after n xs) qs) =
          ((gapV V n).edit (G, σ) e).cost :: moveTimes (playOn (gapV V n) (listW n) ((editG G e).val.1, (movesV V σ (editG G e).val.2).val) (e.after n xs) qs) := by
        simp only [moveTimes, List.filter_cons, k, ite_true, List.map_cons]
      refine ⟨fun d hd i c hc => ?_, ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · cases hc; cases k
        · exact h1 d hd i c hc
      · rw [et, List.sum_cons, List.length_cons]
        have a5' : ((editG G e).val.2.length : ℝ) + credit n (editG G e).val.1 ≤ credit n G + 5 * lg n ^ 2 := by exact_mod_cast a5
        have := mul_le_mul_of_nonneg_right a5' (by linarith : 0 ≤ U + 17)
        rw [Nat.cast_add, Nat.cast_succ]
        linarith
    | false =>
      have et : moveTimes (⟨.edit e, xs, none, ((gapV V n).edit (G, σ) e).cost⟩ :: playOn (gapV V n) (listW n) ((editG G e).val.1, (movesV V σ (editG G e).val.2).val) (e.after n xs) qs) =
          moveTimes (playOn (gapV V n) (listW n) ((editG G e).val.1, (movesV V σ (editG G e).val.2).val) (e.after n xs) qs) := by
        simp only [moveTimes, List.filter_cons, k]; rfl
      cases e with
      | ins i c => cases k
      | del i => cases k
      | set i c =>
        rw [set_credit hG] at h2
        refine ⟨fun d hd i' c' hc => ?_, by rw [et]; exact h2⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · refine one.trans ?_
          have l1 : ((editG G (.set i c)).val.2.length : ℝ) ≤ 1 := by exact_mod_cast setG_one G i c
          have := mul_le_mul_of_nonneg_right l1 (by linarith : 0 ≤ U + 17)
          linarith
        · exact h1 d hd i' c' hc

end RangeLIS.PaperText.XGap
