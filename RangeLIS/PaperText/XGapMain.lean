import RangeLIS.PaperText.XGapRun

/-!
# From assignments and range queries to insertions, deletions and empty places

* **`gap_fixed`**: `GapStep` of `XGapSpec.lean`.
* **`lists_right`**: `Lists`: from a structure for integers, against an adversary that sees the answers.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)
open RangeLIS.BelowHalf (Service)

variable {τ : Type}

section gap
variable (V : Dyn τ Arr (ℕ × Option ℤ)) {ok : ℤ → Prop} {n : ℕ}

/-- A structure that does nothing. -/
def idle : Dyn Unit Arr (ℕ × Option ℤ) := ⟨Unit, fun _ _ => pure (), fun _ _ => pure (), fun _ _ _ => pure 0⟩

/-- The requests to the array do not depend on the structure for it: they name cells of the array, and there are at most `5 lg² n + 1` for each request to the list, amortised. -/
theorem downs_facts (qs : List (Op Edit)) {G : GapSt} {xs : Arr} (h : Holds n xs G) (hx : Vals ok xs) (hq : ∀ q ∈ qs, ListOk ok q) :
    (∀ q ∈ downs G qs, CellsOk ok (slotN n) q) ∧ (downs G qs).length + credit n (layG G qs) ≤ credit n G + qs.length * (5 * lg n ^ 2 + 1) :=
  have := gap_run idle 0 qs G () xs h hx hq
  ⟨this.2.1, this.2.2.1⟩

/-- The start of the list structure: that of the array structure on the cells, and `131 n` steps. -/
theorem gap_start (hn : 1 ≤ n) {xs : Arr} (hx : xs.length ≤ n) (ω : τ) :
    ((gapV V n).start ω xs).val = ((startG n xs).val, (V.start ω (cellsOf (startG n xs).val)).val) ∧ ((gapV V n).start ω xs).cost ≤ (V.start ω (cellsOf (startG n xs).val)).cost + 131 * n := by
  obtain ⟨-, a2, -, a4⟩ := startG_spec hn hx
  constructor
  · simp only [gapV, val_bind, val_pure, a2]
  · simp only [gapV, val_bind, cost_bind, cost_tick, cost_pure, a2]; omega

theorem gap_fixed {tapes : Finset τ} {T : ℕ} {δ P U Q : ℝ} (hn : 1 ≤ n) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (F : Fixed V cellsW (fun a => a.length = slotN n ∧ Vals ok a) (CellsOk ok (slotN n)) tapes (T * (5 * lg n ^ 2 + 1)) δ P U Q) :
    Fixed (gapV V n) (listW n) (fun xs => xs.length ≤ n ∧ Vals ok xs) (ListOk ok) tapes T δ (P + 200 * n) (5 * lg n ^ 2 * (U + 20)) (Q + 2 * lg n + 4) := by
  have cells : ∀ xs : Arr, xs.length ≤ n → Vals ok xs → (cellsOf (startG n xs).val).length = slotN n ∧ Vals ok (cellsOf (startG n xs).val) := fun xs h1 h2 =>
    have h := (startG_spec hn h1).1
    ⟨h.length_cells, fun v hv => h2 v (h.mem_cells hv)⟩
  have run := fun (ω : τ) (xs : Arr) (hx : xs.length ≤ n ∧ Vals ok xs) (qs : List (Op Edit)) (hq : ∀ q ∈ qs, ListOk ok q) =>
    gap_run V (ok := ok) (n := n) Q qs (startG n xs).val (V.start ω (cellsOf (startG n xs).val)).val xs (startG_spec hn hx.1).1 hx.2 hq
  refine ⟨fun xs hx qs hq hT => ?_, fun ω hω xs hx => ?_, fun ω hω xs hx qs hq => ?_, fun ω hω xs hx qs hq => ?_⟩
  · have c0 : credit n (startG n xs).val = 0 := (startG_spec hn hx.1).2.2.1
    refine (F.right _ (cells xs hx.1 hx.2) (downs (startG n xs).val qs) ?_ ?_).trans (prob_up _ fun ω h => ?_)
    · exact (downs_facts qs (startG_spec hn hx.1).1 hx.2 hq).1
    · have := (downs_facts qs (startG_spec hn hx.1).1 hx.2 hq).2
      rw [c0, Nat.zero_add] at this
      exact (Nat.le_add_right _ _).trans (this.trans (Nat.mul_le_mul_right _ hT))
    · rw [(gap_start V hn hx.1 ω).1]
      exact (run ω xs hx qs hq).1.right h
  · have h1 := F.start ω hω _ (cells xs hx.1 hx.2)
    have h2 : (((gapV V n).start ω xs).cost : ℝ) ≤ (V.start ω (cellsOf (startG n xs).val)).cost + 131 * n := by exact_mod_cast (gap_start V hn hx.1 ω).2
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [(gap_start V hn hx.1 ω).1]
    obtain ⟨h1, h2, -, h4⟩ := run ω xs hx qs hq
    have h3 := F.edits ω hω _ (cells xs hx.1 hx.2) _ h2
    rw [(startG_spec hn hx.1).2.2.1, Nat.zero_add] at h4
    dsimp only at h3 ⊢
    set L' := playOn V cellsW (V.start ω (cellsOf (startG n xs).val)).val (cellsOf (startG n xs).val) (downs (startG n xs).val qs)
    have h5 : ((editTimes L').length : ℝ) ≤ edits qs * (5 * lg n ^ 2) := by exact_mod_cast (Nat.le_add_right _ _).trans h4
    have h6 : ((editTimes (playOn (gapV V n) (listW n) ((startG n xs).val, (V.start ω (cellsOf (startG n xs).val)).val) xs qs)).sum : ℝ) ≤ (editTimes L').sum + 17 * (editTimes L').length + (4 * lg n + 6) * edits qs := by exact_mod_cast h1.sum
    have h7 : (2 : ℝ) ≤ lg n := by exact_mod_cast two_le_lg n
    have h8 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ U + 17)
    have h9 : (4 * (lg n : ℝ) + 6) * edits qs ≤ 5 * lg n ^ 2 * 3 * edits qs := mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    rw [h1.number]
    refine h6.trans ?_
    linarith [mul_comm ((editTimes L').length : ℝ) U]
  · rw [(gap_start V hn hx.1 ω).1]
    exact (run ω xs hx qs hq).1.asks hQ (F.asks ω hω _ (cells xs hx.1 hx.2) _ (run ω xs hx qs hq).2.1)

end gap

/-- A contract with greater bounds. -/
theorem Against.mono {α ε : Type} {V : Dyn τ α ε} {W : World α ε} {Init : α → Prop} {Ok : Op ε → Prop} {tapes : Finset τ} {T : ℕ} {δ P U Q P' U' Q' : ℝ} (A : Against V W Init Ok tapes T δ P U Q) (hP : P ≤ P') (hU : U ≤ U') (hQ : Q ≤ Q') :
    Against V W Init Ok tapes T δ P' U' Q' where
  right := A.right
  start ω hω a ha := (A.start ω hω a ha).trans hP
  edits ω hω a ha adv hadv t k := (A.edits ω hω a ha adv hadv t k).trans (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg k))
  asks ω hω a ha adv hadv t e he l r h := (A.asks ω hω a ha adv hadv t e he l r h).trans hQ

/-- **From assignments and range queries to insert, delete, assign, empty and range queries.** -/
theorem lists_right (S : Service τ) (b : ℤ) {n : ℕ} {tapes : Finset τ} {T : ℕ} {δ P U Q : ℝ} (hn : 1 ≤ n) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (F : Fixed (ofService S) intsW (fun A => A.length = 2 * slotN n) (IntsOk (2 * slotN n)) tapes (T * (5 * lg n ^ 2 + 1)) δ P U Q) :
    Against (gapV (botV (ofService S) b) n) (listW n) (fun xs => xs.length ≤ n ∧ Vals (b < ·) xs) (ListOk (b < ·)) tapes T δ (P + 300 * n) (5 * lg n ^ 2 * (U + 21)) (Q + 2 * lg n + 5) := by
  have h1 := gap_fixed (botV (ofService S) b) hn (by linarith) (by linarith) (bot_fixed (ofService S) b F)
  have h2 := coupled _ _ (by positivity) h1
  have h3 : (slotN n : ℝ) ≤ 12 * n := by exact_mod_cast slotN_le' hn
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact h2.mono (by linarith) (le_of_eq (by ring)) (by linarith)

end RangeLIS.PaperText.XGap
