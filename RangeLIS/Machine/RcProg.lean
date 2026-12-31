import RangeLIS.Machine.RcNew

/-!
# The program for one step of the heap machine, with reference counts

Places: `0` the program that runs, `1` its argument or the result, `2` the stack, `14` a word that is kept for later. `5` to `9` are for the step. Register `6` is `1` if the heap
machine is busy and `2` if it has returned.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In)

/-- A copy of the word in `i`, with a reference of its own. -/
def copyC (d i : Slot) : Cmd := .op (.move (lo d) (lo i)) ;; .op (.move (hi d) (hi i)) ;; keepC d

/-- Instruction number `13` on the word in the place 1. -/
def primC : Cmd :=
  isC 13 0 .skip <|
  isC 13 10 (dropC 1 ;; .op (.const 2 0) ;; .op (.move 3 8)) <|
  isC 13 9 (isC 2 1 (.op (.const 3 0)) .skip ;; .op (.load 3 3) ;; .op (.const 2 0)) <|
  readC 1 7 8 ;; dropC 1 ;; (
  isC 13 1 (dropC 8 ;; moveC 1 7) <|
  isC 13 2 (dropC 7 ;; moveC 1 8) <|
  prim2C)

/-- A step of a program that runs. -/
def codeC : Cmd :=
  readC 0 5 6 ;; (
  isC (hi 5) 0 (dropC 1 ;; moveC 1 6 ;; .op (.const 6 2)) <|
  isC (hi 5) 1 (readC 6 7 8 ;; dropC 6 ;; dropC 0 ;; moveC 0 7 ;; litC 9 0 ;; newC 8 9 8 ;; newC 2 8 2) <|
  isC (hi 5) 2 (readC 6 7 8 ;; dropC 6 ;; dropC 0 ;; moveC 0 7 ;; copyC 7 1 ;; newC 8 8 7 ;; litC 9 1 ;; newC 8 9 8 ;; newC 2 8 2) <|
  isC (hi 5) 3 (readC 6 7 8 ;; dropC 6 ;; dropC 0 ;; readC 1 6 9 ;; dropC 1 ;; moveC 1 9 ;;
    isC (lo 6) 0 (isC (hi 6) 0 (dropC 7 ;; moveC 0 8) (dropC 8 ;; moveC 0 7)) (dropC 8 ;; moveC 0 7) ;; dropC 6) <|
  isC (hi 5) 4 (dropC 6 ;; dropC 0 ;; readC 1 7 8 ;; dropC 8 ;; readC 7 0 9 ;; dropC 9 ;; dropC 7) <|
  primC ;; .op (.const 6 2))

/-- A step of a program that has returned. -/
def frameC : Cmd :=
  readC 2 5 6 ;; dropC 2 ;; moveC 2 6 ;; readC 5 7 8 ;; dropC 5 ;; (
  isC (hi 7) 0 (dropC 0 ;; moveC 0 8 ;; .op (.const 6 1)) <|
  isC (hi 7) 1 (dropC 0 ;; readC 8 0 9 ;; dropC 8 ;; litC 5 2 ;; newC 5 5 1 ;; moveC 1 9 ;; newC 2 5 2 ;; .op (.const 6 1)) <|
  newC 1 8 1)

/-- The words of the registers of the heap machine, and the word that is kept. -/
def words (c x k e : Word) : Slot → Option Word := fun i => if i = 0 then some c else if i = 1 then some x else if i = 2 then some k else if i = 14 then some e else none

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K : ℕ} {X : ℕ → ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {O O' : Slot → Option Word} {g : Place}
  {i d : Slot} {w : Word} {n : ℕ}

theorem wp_copy (F : Fit R M b N) (o : Own M b N K X h J O r m g) (own : O i = some w) (hd : ok d = true) (no : O d = none)
    (q : ∀ r' m', Own M b N K X h J (put O d (some w)) r' m' g → Q r' m') : wp R (copyC d i) Q H r m := by
  have a := (lo_hi d d).1
  have c := (lo_hi d i).1.symm
  obtain ⟨h0, h1⟩ := o.regs i w own
  obtain ⟨G, f1, f2, f3, f4⟩ := o.near
  have o' := o.toHeld.gain (r' := set (set r (lo d) (r (lo i))) (hi d) (r (hi i))) hd (by simp only [set, a, ite_true, ite_false]; exact h0) (by simp only [set, ite_true]; exact h1)
    ⟨G, f1, f2, f3, f4, f3 i w own⟩ (fun j hj => by
      simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
      simp only [set, hj, ite_false])
  have o₀ : Held M b N K X h J O (set (set r (lo d) (r (lo i))) (hi d) (r (hi i))) g := o'.less fun j w hw => by
    rw [put_ne _ _ (by rintro rfl; rw [no] at hw; cases hw)]; exact hw
  have e : wp R (copyC d i) Q H r m = wp R (keepC d) Q H (set (set r (lo d) (r (lo i))) (hi d) (r (hi i))) m := by simp only [copyC, wp, set, c, ite_false]
  rw [e]
  have h9 := ok_ne hd (k := 9) (by decide)
  refine wp_keep F o₀ ?_ hd no (by simp only [set, a, ite_true, ite_false]; exact h0) (by simp only [set, ite_true]; exact h1) (fun x hx => ?_) (fun F _ f => f i w own)
    fun r' m' o' _ => q r' m' o'
  · simp only [set, h9.1.symm, h9.2.symm, ite_false]; exact o.mem
  · have := roots_ge (X := X) (O := O) (hx ▸ own); unfold refs; omega

/-- What to do next. -/
theorem wp_mode (F : Fit R M b N) (o : Own M b N K X h J O r m g) (q : ∀ r', Own M b N K X h (n, J.2) O r' m g → Q r' m) (hn : n < 16 := by norm_num) :
    wp R (.op (.const 6 n)) Q H r m := by
  refine ⟨small F n hn, q _ ⟨⟨o.free, o.word, fun i w hw => ?_, o.most, o.full, o.near, o.few, ⟨rfl, o.mode.2⟩, o.none'⟩, o.mem⟩⟩
  have := ok_ne (o.good hw) (k := 6) (by decide)
  simp only [set, this.1, this.2, ite_false]
  exact o.regs i w hw

/-- (Not proved by `rfl`, for then `simp` leaves the unfolding of `wp` to the kernel, and this takes exponential time.) -/
theorem wp_seqs (c d : Cmd) : wp R (c ;; d) Q H = wp R c (wp R d Q H) H := funext fun _ => funext fun _ => propext Iff.rfl

theorem all_slots {P : Slot → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10 ∧ P 11 ∧ P 12 ∧ P 13 ∧ P 14 ∧ P 15) : ∀ i, P i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  intro i; fin_cases i <;> assumption

/-- The end of a step: only numbers are left over. (By rewriting: to compare two nested `put` by unfolding takes exponential time.) -/
macro "rest" : tactic => `(tactic| (
  refine all_slots ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (refine Or.inl ?_
         simp only [put, words, RangeLIS.Machine.Sim.push2, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
         done)
      | (refine Or.inr ⟨?_, ?_⟩
         · simp only [put, words, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
         · simp only [put, words, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
           exact ⟨_, rfl⟩)))

end RangeLIS.Ram.Rc
