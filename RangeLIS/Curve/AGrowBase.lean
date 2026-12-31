import RangeLIS.Curve.AGrowStatements
import RangeLIS.PaperText.XGrowTrade

/-!
# Lists for the whole curve, part 1: the first updates may take `X` more

**Paper:** `cor:lists`, `cor:growth`.

`CurveBounds` says that the first `m` updates take `D (X + m U)` steps.  The theorems of paper 2 on empty cells, on the array with gaps and on building again ask for `m U'`.
They are used here with `U' = X + U` for the answers, the queries, the start and the memory (`Extra.coarse`); `Extra` carries the sharp bound for the updates next to it, through the same two reductions (`bot_extra`, `gap_extra`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.Curve.Top (CurveBounds)

/-- On fixed requests all updates together take at most `X + m U` steps, if they are `m`. -/
def Extra {τ α ε : Type} (V : Dyn τ α ε) (W : World α ε) (Init : α → Prop) (Ok : Op ε → Prop) (tapes : Finset τ) (X U : ℝ) : Prop :=
  ∀ ω ∈ tapes, ∀ a, Init a → ∀ qs : List (Op ε), (∀ q ∈ qs, Ok q) → let L := playOn V W (V.start ω a).val a qs
    ((editTimes L).sum : ℝ) ≤ X + (editTimes L).length * U

/-- With `X + U` for each update. -/
theorem Extra.coarse {τ α ε : Type} {V : Dyn τ α ε} {W : World α ε} {Init : α → Prop} {Ok : Op ε → Prop} {tapes : Finset τ} {X U : ℝ} (h : Extra V W Init Ok tapes X U) (hX : 0 ≤ X) :
    ∀ ω ∈ tapes, ∀ a, Init a → ∀ qs : List (Op ε), (∀ q ∈ qs, Ok q) → let L := playOn V W (V.start ω a).val a qs
      ((editTimes L).sum : ℝ) ≤ (editTimes L).length * (X + U) := by
  intro ω hω a ha qs hq L
  have h1 := h ω hω a ha qs hq
  change ((editTimes L).sum : ℝ) ≤ X + (editTimes L).length * U at h1
  cases k : editTimes L with
  | nil => simp
  | cons s l =>
    rw [k] at h1
    have : (1 : ℝ) ≤ ((s :: l).length : ℕ) := by rw [List.length_cons]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) l.length]
    rw [mul_add]
    exact h1.trans (add_le_add (le_mul_of_one_le_left hX this) le_rfl)

section array
variable {S : Service (List Bool)} {St : Stored} {B D X U W : ℝ} {nb N : ℕ}

/-- **The structure for integers on fixed requests.** -/
theorem fixed_of_curve (hN : 1 ≤ N) (hX : 0 ≤ D * X) (h : CurveBounds S St B D nb N X U W) {T : ℕ} (hT : (T : ℝ) ≤ (N : ℝ) ^ B) :
    Fixed (ofService S) intsW (fun A => A.length = N) (IntsOk N) (tapes nb) T ((N : ℝ) ^ (-B)) (D * X) (D * X + D * U) (D * W) ∧
      Extra (ofService S) intsW (fun A => A.length = N) (IntsOk N) (tapes nb) (D * X) (D * U) := by
  have run := fun (w : List Bool) (A : List ℤ) (hA : A.length = N) (qs : List (Op (ℕ × ℤ))) =>
    (play_advOf S N qs qs (S.start w A).val (fun i => A.getD (i - 1) 0) [] rfl).1
  have same : ∀ A : List ℤ, A.length = N → E.arr N (fun i => A.getD (i - 1) 0) = A := fun A hA => by rw [← hA]; exact arr_of A
  have ex : Extra (ofService S) intsW (fun A => A.length = N) (IntsOk N) (tapes nb) (D * X) (D * U) := fun w hw A hA qs hq => by
    obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
    rw [same A hA] at h1
    have := run w A hA qs
    rw [same A hA] at this
    change ((editTimes (playOn (ofService S) intsW (S.start w A).val A qs)).sum : ℝ) ≤ _ + (editTimes (playOn (ofService S) intsW (S.start w A).val A qs)).length * _
    rw [this, times_of]
    have h2 := ((h1 w hw).2 qs.length).2.2 (E.assignTimes (E.play S (advOf qs) qs.length (S.start w A).val (fun i => A.getD (i - 1) 0) [])).length
    rw [List.take_length] at h2
    exact h2.trans (le_of_eq (by ring))
  refine ⟨⟨fun A hA qs hq hl => ?_, fun w hw A hA => ?_, ex.coarse hX, fun w hw A hA qs hq => ?_⟩, ex⟩
  · obtain ⟨h1, -⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
    rw [same A hA] at h1
    refine (h1 qs.length ((Nat.cast_le.2 hl).trans hT)).trans (prob_up _ fun w hr => ?_)
    have := run w A hA qs
    rw [same A hA] at this
    change AllRight intsW (playOn (ofService S) intsW (S.start w A).val A qs)
    rw [this]
    exact right_of N hr (play_in S (advOf_in hN hq) _ _ _ _)
  · obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf []) (advOf_in hN fun q hq => by cases hq)
    rw [same A hA] at h1
    exact (h1 w hw).1
  · obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
    rw [same A hA] at h1
    have := run w A hA qs
    rw [same A hA] at this
    change AsksLe (playOn (ofService S) intsW (S.start w A).val A qs) _
    rw [this]
    intro d hd l r hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    cases k : e.op with
    | assign p y => rw [ofDone, k] at hl; cases hl
    | report i j => exact ((h1 w hw).2 qs.length).2.1 e he i j k

/-- **Its memory.** -/
theorem mem_of_curve (hN : 1 ≤ N) (h : CurveBounds S St B D nb N X U W) {w : List Bool} (hw : w ∈ tapes nb) {A : List ℤ} (hA : A.length = N) {qs : List (Op (ℕ × ℤ))} (hq : ∀ q ∈ qs, IntsOk N q) :
    ∃ M : ℕ, (M : ℝ) ≤ D * X ∧ memS St w A qs M := by
  obtain ⟨-, h1⟩ := h (fun i => A.getD (i - 1) 0) (advOf qs) (advOf_in hN hq)
  rw [show E.arr N (fun i => A.getD (i - 1) 0) = A by rw [← hA]; exact arr_of A] at h1
  exact ((h1 w hw).2 qs.length).1

end array

section steps
variable {τ : Type} {tapes : Finset τ} {X U : ℝ}

/-- One step more for each update. -/
theorem bot_extra {V : Dyn τ (List ℤ) (ℕ × ℤ)} {b : ℤ} {N : ℕ} (F : Extra V intsW (fun A => A.length = 2 * N) (IntsOk (2 * N)) tapes X U) :
    Extra (botV V b) cellsW (fun a => a.length = N ∧ Vals (b < ·) a) (CellsOk (b < ·) N) tapes X (U + 1) := by
  intro ω hω a ha qs hq
  have h1 := F ω hω (twice b a) (show (twice b a).length = 2 * N by rw [length_twice, ha.1]) (qs.map (downB b)) fun q hq' => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq'
    exact downB_ok b (hq p hp)
  obtain ⟨-, h2, h3, -⟩ := bot_run V b 0 qs (V.start ω (twice b a)).val a ha.1 ha.2 hq
  have sv : ((botV V b).start ω a).val = (V.start ω (twice b a)).val := by simp only [botV, val_bind, (twiceS_spec b a).1]
  dsimp only at h1 ⊢
  rw [sv, h3, h2, Nat.cast_add, mul_add, mul_one, ← add_assoc]
  exact add_le_add h1 le_rfl

/-- "The first `t` updates are `Õ(t)` assignments." -/
theorem gap_extra {V : Dyn τ Arr (ℕ × Option ℤ)} {ok : ℤ → Prop} {n : ℕ} (hn : 1 ≤ n) (hU : 0 ≤ U) (F : Extra V cellsW (fun a => a.length = slotN n ∧ Vals ok a) (CellsOk ok (slotN n)) tapes X U) :
    Extra (gapV V n) (listW n) (fun xs => xs.length ≤ n ∧ Vals ok xs) (ListOk ok) tapes X (5 * lg n ^ 2 * (U + 20)) := by
  intro ω hω xs hx qs hq
  have g := (startG_spec hn hx.1).1
  rw [(gap_start V hn hx.1 ω).1]
  obtain ⟨h1, h2, -, h4⟩ := gap_run V (ok := ok) (n := n) 0 qs (startG n xs).val (V.start ω (cellsOf (startG n xs).val)).val xs g hx.2 hq
  have h3 := F ω hω _ ⟨g.length_cells, fun v hv => hx.2 v (g.mem_cells hv)⟩ _ h2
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

/-- The same against an adversary, for the first `k` updates. -/
theorem Extra.against {α ε : Type} {V : Dyn τ α ε} {W : World α ε} {Init : α → Prop} {Ok : Op ε → Prop} (hU : 0 ≤ U) (F : Extra V W Init Ok tapes X U) {ω : τ} (hω : ω ∈ tapes) {a : α} (ha : Init a) {adv : Adv ε} (hadv : ∀ seen, Ok (adv seen)) (t k : ℕ) :
    (((editTimes (play V W adv t (V.start ω a).val a [])).take k).sum : ℝ) ≤ X + k * U := by
  obtain ⟨m, hm⟩ := editTimes_take (play V W adv t (V.start ω a).val a []) k
  have len : ((editTimes (play V W adv t (V.start ω a).val a [])).take k).length ≤ k := List.length_take_le _ _
  rw [hm, play_eq V W, playOn_take] at len ⊢
  refine (F ω hω a ha _ fun q hq => play_ok V W adv hadv t _ a [] q (List.mem_of_mem_take hq)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast len) hU)

end steps

end RangeLIS.PaperText.XGap
