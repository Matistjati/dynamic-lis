import RangeLIS.Machine.RcRun
import RangeLIS.Machine.RamIO

/-!
# One operation on the word RAM

Before an operation, the environment writes it into the registers `10` to `13` (`opRegs`). `opC` makes the pairs of the operation and of (state, operation), and starts the program.
At the end the answer is in `12 13` (`wp_end₁`; `wp_end₀`: the end of preprocessing). `turn_rc` in `RcTurn.lean` puts this together.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree)
open RangeLIS.Machine.Sim

/-- What to do for a new operation. The first state is in the place 1, the program in 14. -/
def opC : Cmd :=
  .op (.move 15 11) ;; .op (.const 14 0) ;;
  isC 10 2 (newC 8 7 6 ;; litC 5 1) (isC 10 1 (litC 9 0 ;; newC 8 6 9) (litC 8 0) ;; newC 8 7 8 ;; litC 5 0) ;;
  newC 8 5 8 ;; newC 1 1 8 ;; copyC 0 14 ;; litC 2 0 ;; .op (.const 6 1)

/-- Between two operations: the state `d`, and the program `p`. -/
def idle (d p : Word) : Slot → Option Word := fun i => if i = 1 then some d else if i = 14 then some p else none

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K S : ℕ} {X : ℕ → ℕ} {h h' : Heap} {j : ℕ × ℕ} {g : Place} {c d x k e v p : Word} {boot : Cmd}

/-- As `rest`. -/
macro "rest'" : tactic => `(tactic| (
  refine all_slots ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (refine Or.inl ?_
         simp only [put, words, idle, RangeLIS.Final.Op.tree, RangeLIS.Final.Tree.load, RangeLIS.Final.cell, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
         done)
      | (refine Or.inr ⟨?_, ?_⟩
         · simp only [put, words, idle, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
         · simp only [put, words, idle, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
           exact ⟨_, rfl⟩)))

/-- A place without a word may change. -/
theorem Own.other {O : Slot → Option Word} {J : ℕ × ℕ × ℕ} {d : Slot} (o : Own M b N K X h J O r m g) (hd : ok d = true) (no : O d = none) (e : ∀ j, j ≠ lo d → j ≠ hi d → r' j = r j) :
    Own M b N K X h J O r' m g := by
  have sp : ∀ k ∈ [(6 : Reg), 7, 8, 9, 20, 21], r' k = r k := fun k hk => by
    have := ok_ne hd (k := k) (by revert k; decide)
    exact e k this.1.symm this.2.symm
  refine ⟨⟨(sp 7 (by decide)).trans o.free, (sp 8 (by decide)).trans o.word, fun i w hw => ?_, o.most, o.full, o.near, o.few,
    ⟨(sp 6 (by decide)).trans o.mode.1, (sp 20 (by decide)).trans o.mode.2.1, (sp 21 (by decide)).trans o.mode.2.2⟩, o.none'⟩, by rw [sp 9 (by decide)]; exact o.mem⟩
  have ne : i ≠ d := by rintro rfl; rw [no] at hw; cases hw
  have a := lo_hi i d
  have c := (lo_hi d i).1.symm
  rw [e _ (a.2 ne).1 a.1, e _ c (a.2 ne).2]
  exact o.regs i w hw

/-- What `opC` makes. -/
abbrev Begun (M : Final.Machine) (b N K : ℕ) (X : ℕ → ℕ) (j : ℕ × ℕ) (h : Heap) (d p : Word) (q : Op) : Post := fun r' m' =>
  ∃ g', Own M b N (K + 4) X (Final.cons (q.tree.load h).1 d (q.tree.load h).2).1 (1, j) (words p (Final.cons (q.tree.load h).1 d (q.tree.load h).2).2 (.num 0) p) r' m' g'

theorem wp_opC (F : Fit R M b N) (le : K + 4 ≤ N) (q : Op) (o : Own M b N K X h (3, j) (idle d p) r m g) : wp R opC (Begun M b N K X j h d p q) H (opRegs q r) m := by
  have l := small F
  have o₅ : ∀ r' : Reg → ℕ, (∀ j, j ≠ 10 → j ≠ 11 → r' j = r j) → Own M b N K X h (3, j) (idle d p) r' m g := fun r' e => o.other (d := 5) rfl rfl e
  -- the first two instructions
  have o₇ : ∀ {O : Slot → Option Word} {r₀ : Reg → ℕ} {x : ℕ}, Own M b N K X h (3, j) O r₀ m g → O 7 = none → r₀ 11 = x →
      Own M b N K X h (3, j) (put O 7 (some (.num x))) (set (set r₀ 15 (r₀ 11)) 14 0) m g := fun {O r₀ x} o no e =>
    o.number (d := 7) rfl no (by simp [set, lo, tag_num]) (by simp [set, hi, e]) fun j hj => by
      simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
      have h1 : j ≠ 14 := hj.1
      have h2 : j ≠ 15 := hj.2.1
      simp only [set, h1, h2, ite_false]
  unfold opC
  simp only [wp_seqs]
  cases q with
  | query a c =>
    have o := (o₅ (set (set r 10 2) 11 a) (fun j h1 h2 => by simp only [set, h1, h2, ite_false])).number (d := 6) (z := (c : ℤ)) (r' := opRegs (.query a c) r) rfl rfl
      (by simp [opRegs, set, lo, tag_num, sign]) (by simp [opRegs, set, hi]) (fun j hj => by
        simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
        have h1 : j ≠ 12 := hj.1
        have h2 : j ≠ 13 := hj.2.1
        simp only [opRegs, set, h1, h2, ite_false])
    have o := o₇ o rfl (x := a) (by simp [opRegs, set])
    refine ⟨l 0 (by norm_num), wp_yes F o (by simp [opRegs, set]) (by norm_num) (by decide) fun r o _ => ?_⟩
    simp only [wp_seqs]
    refine wp_new F o (by omega) (u := 7) (v := 6) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine wp_lit F o (z := 1) rfl rfl fun r o => ?_
    refine wp_new F o (by omega) (u := 5) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine wp_new F o (by omega) (u := 1) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine wp_copy F o (i := 14) rfl rfl rfl fun r m o => ?_
    refine wp_lit F o (z := 0) rfl rfl fun r o => ?_
    exact wp_mode F o fun r o => ⟨g, (o.weak (by rest')).mono (by omega)⟩
  | assign a v =>
    cases v with
    | none =>
      have o := o₇ (o₅ (opRegs (.assign a none) r) (fun j h1 h2 => by simp only [opRegs, set, h1, h2, ite_false])) rfl (x := a) (by simp [opRegs, set])
      refine ⟨l 0 (by norm_num), wp_no F o (by simp [opRegs, set]) (by norm_num) (by decide) fun r₁ o e1 => ?_⟩
      simp only [wp_seqs]
      refine wp_no F o (by rw [e1 _ (by decide)]; simp [opRegs, set]) (by norm_num) (by decide) fun r o _ => ?_
      refine wp_lit F o (z := 0) rfl rfl fun r o => ?_
      refine wp_new F o (by omega) (u := 7) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
      refine wp_lit F o (z := 0) rfl rfl fun r o => ?_
      refine wp_new F o (by omega) (u := 5) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
      refine wp_new F o (by omega) (u := 1) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
      refine wp_copy F o (i := 14) rfl rfl rfl fun r m o => ?_
      refine wp_lit F o (z := 0) rfl rfl fun r o => ?_
      exact wp_mode F o fun r o => ⟨g, (o.weak (by rest')).mono (by omega)⟩
    | some v =>
      have o := (o₅ (set (set r 10 1) 11 a) (fun j h1 h2 => by simp only [set, h1, h2, ite_false])).number (d := 6) (z := v) (r' := opRegs (.assign a (some v)) r) rfl rfl
        (by simp [opRegs, set, lo, tag_num, sign]) (by simp [opRegs, set, hi]) (fun j hj => by
          simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
          have h1 : j ≠ 12 := hj.1
          have h2 : j ≠ 13 := hj.2.1
          simp only [opRegs, set, h1, h2, ite_false])
      have o := o₇ o rfl (x := a) (by simp [opRegs, set])
      refine ⟨l 0 (by norm_num), wp_no F o (by simp [opRegs, set]) (by norm_num) (by decide) fun r₁ o e1 => ?_⟩
      simp only [wp_seqs]
      refine wp_yes F o (by rw [e1 _ (by decide)]; simp [opRegs, set]) (by norm_num) (by decide) fun r o _ => ?_
      simp only [wp_seqs]
      refine wp_lit F o (z := 0) rfl rfl fun r o => ?_
      refine wp_new F o (by omega) (u := 6) (v := 9) rfl rfl (by decide) rfl rfl fun r m g o => ?_
      refine wp_new F o (by omega) (u := 7) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
      refine wp_lit F o (z := 0) rfl rfl fun r o => ?_
      refine wp_new F o (by omega) (u := 5) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
      refine wp_new F o (by omega) (u := 1) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
      refine wp_copy F o (i := 14) rfl rfl rfl fun r m o => ?_
      refine wp_lit F o (z := 0) rfl rfl fun r o => ?_
      exact wp_mode F o fun r o => ⟨g, (o.weak (by rest')).mono (by omega)⟩

/-- The end of preprocessing. -/
theorem wp_end₀ (F : Fit R M b N) {j' : ℕ} (o : Own M b N K X h (2, 0, j') (words c v k e) r m g) (hk : ∃ z, k = .num z) :
    wp R endC Q (fun r' m' => ∃ g', Own M b N K X h (3, 1, j') (idle v e) r' m' g') r m := by
  obtain ⟨z, rfl⟩ := hk
  unfold endC
  simp only [wp_seqs]
  refine wp_drop F o (i := 0) rfl fun r m g o => ?_
  refine wp_mode F o fun r o => ?_
  refine wp_no F o (by rw [o.mode.2.1]; simp) (by norm_num) (by decide) fun r o _ => ?_
  refine ⟨small F 1 (by norm_num), g, Own.weak (O := put (words c v (.num z) e) 0 none) ⟨⟨o.free, o.word, fun i w hw => ?_, o.most, o.full, o.near, o.few, ⟨o.mode.1, rfl, o.mode.2.2⟩, o.none'⟩, o.mem⟩
    (by rest')⟩
  have := ok_ne (o.good hw) (k := 20) (by decide)
  simp only [set, this.1, this.2, ite_false]
  exact o.regs i w hw

/-- The end of an operation: the answer `z` is in the registers `12 13`. -/
theorem wp_end₁ (F : Fit R M b N) {j' : ℕ} {z y : ℤ} (o : Own M b N K X h (2, 1, j') (words c v (.num y) e) r m g) (hv : h.at v = some (d, .num z)) :
    wp R endC Q (fun r' m' => r' 12 = tag (.num z) ∧ r' 13 = z.natAbs ∧ ∃ g', Own M b N K X h (3, 1, j') (idle d e) r' m' g') r m := by
  unfold endC
  simp only [wp_seqs]
  refine wp_drop F o (i := 0) rfl fun r m g o => ?_
  refine wp_mode F o fun r o => ?_
  refine wp_yes F o o.mode.2.1 (by norm_num) (by decide) fun r o _ => ?_
  simp only [wp_seqs]
  refine wp_read F o (i := 1) rfl hv rfl rfl rfl rfl (by decide) fun r m o => ?_
  refine wp_drop F o (i := 1) rfl fun r m g o => ?_
  refine wp_move o (i := 5) (d := 1) rfl rfl rfl fun r o => ?_
  have := o.regs 6 _ rfl
  exact ⟨this.1, this.2, g, o.weak (by rest')⟩

end RangeLIS.Ram.Rc
