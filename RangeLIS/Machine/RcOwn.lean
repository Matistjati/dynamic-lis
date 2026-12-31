import RangeLIS.Machine.RcReuse

/-!
# Programs that count references

Registers are used in pairs: the *place* `i` is the registers `2 i`, `2 i + 1`, enough for one word of the heap machine. `Own … O …`: the place `i` holds the word `O i`,
and this reference is counted; if `O i = none`, nothing is said about the place. Not for words: 3 (`6`: what to do next; `7`: the first cell that was never used), 4
(`8`: the word size; `9`: the first dead pair), 10 (`20 21`: more on what to do next), 11 (`22 23`) and 15 (`30 31`) for addresses and constants. 12 and 13 are used in `newC` only.

`keepC`, `dropC`: one reference more, or less. `readC`: read a pair. `newC`: make one. Each is a constant number of instructions.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In)

abbrev Slot := Fin 16

def lo (i : Slot) : Reg := ⟨2 * i.val, by omega⟩

def hi (i : Slot) : Reg := ⟨2 * i.val + 1, by omega⟩

/-! ### Programs -/

/-- The word in `i` is copied: one more reference. -/
def keepC (i : Slot) : Cmd :=
  isC (lo i) 2 (.op (.const 23 4) ;; .op (.add 22 (hi i) 23) ;; .op (.load 31 22) ;; .op (.const 23 1) ;; .op (.add 31 31 23) ;; .op (.store 22 31)) .skip

/-- The word in `i` is given up. If this was the last reference, the pair is put before the dead ones. -/
def dropC (i : Slot) : Cmd :=
  isC (lo i) 2 (.op (.const 23 4) ;; .op (.add 22 (hi i) 23) ;; .op (.load 31 22) ;; .op (.const 23 1) ;;
    .ifEq 31 23 (.op (.store 22 9) ;; .op (.move 9 (hi i))) (.op (.sub 31 31 23) ;; .op (.store 22 31))) .skip

/-- The pair in `i` is read into `d`, `e`. -/
def readC (i d e : Slot) : Cmd := get (hi i) (lo d) (hi d) (lo e) (hi e) ;; keepC d ;; keepC e

/-- The word moves from `i` to `d`. -/
def moveC (d i : Slot) : Cmd := .op (.move (lo d) (lo i)) ;; .op (.move (hi d) (hi i))

/-- The number `n`. -/
def litC (d : Slot) (n : ℕ) : Cmd := .op (.const (lo d) 0) ;; .op (.const (hi d) n)

/-- The address of five free cells: those of the first dead pair, whose two references are given up now, or new ones. -/
def freeC : Cmd :=
  isC 9 0 (.op (.move 30 7) ;; .op (.const 23 5) ;; .op (.add 7 7 23))
    (.op (.move 30 9) ;; get 30 24 25 26 27 ;; .op (.const 23 4) ;; .op (.add 22 30 23) ;; .op (.load 9 22) ;; dropC 12 ;; dropC 13)

/-- A new pair of the words in `u` and `v`, which are given up; its address is put into `d`. -/
def newC (d u v : Slot) : Cmd :=
  freeC ;; .op (.move 22 30) ;; .op (.const 23 1) ;; .op (.store 22 (lo u)) ;; .op (.add 22 22 23) ;; .op (.store 22 (hi u)) ;; .op (.add 22 22 23) ;; .op (.store 22 (lo v)) ;;
    .op (.add 22 22 23) ;; .op (.store 22 (hi v)) ;; .op (.add 22 22 23) ;; .op (.store 22 23) ;; .op (.move (hi d) 30) ;; .op (.const (lo d) 2)

/-! ### What the registers own -/

/-- `O`, but `v` in the place `d`. -/
def put (O : Slot → Option Word) (d : Slot) (v : Option Word) : Slot → Option Word := fun i => if i = d then v else O i

def one' (o : Option Word) (x : ℕ) : ℕ := match o with
  | some w => one w x
  | none => 0

/-- All references that are not in pairs: `X x` that stay for ever, and those of the places. -/
def roots (X : ℕ → ℕ) (O : Slot → Option Word) (x : ℕ) : ℕ := X x + ∑ i, one' (O i) x

theorem roots_put (X : ℕ → ℕ) (O : Slot → Option Word) (d : Slot) (v : Option Word) (x : ℕ) : roots X (put O d v) x + one' (O d) x = roots X O x + one' v x := by
  unfold roots
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), ← Finset.add_sum_erase _ (fun i => one' (O i) x) (Finset.mem_univ d)]
  have : ∑ i ∈ Finset.univ.erase d, one' (put O d v i) x = ∑ i ∈ Finset.univ.erase d, one' (O i) x :=
    Finset.sum_congr rfl fun i hi => by unfold put; rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [this]
  simp only [put, ite_true]
  omega

theorem roots_le (X : ℕ → ℕ) (O : Slot → Option Word) (x : ℕ) : roots X O x ≤ X x + 16 := by
  unfold roots
  have : ∑ i, one' (O i) x ≤ ∑ _i : Slot, 1 := Finset.sum_le_sum fun i _ => by
    unfold one'
    split
    · exact one_le _ _
    · omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

theorem roots_pos {X : ℕ → ℕ} {O : Slot → Option Word} {x : ℕ} (h : 0 < roots X O x) : 0 < X x ∨ ∃ i, O i = some (.ptr x) := by
  by_cases k : 0 < X x
  · exact .inl k
  · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, one' (O i) x ≠ 0 by unfold roots at h; omega)
    refine .inr ⟨i, ?_⟩
    unfold one' at hi
    split at hi
    · rename_i w e; rw [e, one_pos.1 (Nat.pos_of_ne_zero hi)]
    · omega

theorem roots_ge {X : ℕ → ℕ} {O : Slot → Option Word} {x : ℕ} {i : Slot} (h : O i = some (.ptr x)) : 0 < roots X O x := by
  have := roots_put X O i none x
  rw [h] at this
  simp only [one', one, ite_true] at this
  omega

/-- The places that may hold words. -/
def ok (i : Slot) : Bool := !([3, 4, 10, 11, 12, 13, 15] : List Slot).contains i

/-- The sizes of the RAM: `N` fives of cells from `b` on. -/
structure Fit (R : Size) (M : Final.Machine) (b N : ℕ) : Prop where
  four : 4 ≤ R.w
  word : M.L ≤ R.w
  cells : R.cells < 2 ^ R.w
  room : b + 5 * N + 18 ≤ R.cells

/-- The registers: those of the place `i` hold the word `O i`. At most `K` pairs can be reached from these words and those of `X`; at most `N` fives of cells were used. `J`: the
numbers in the registers `6`, `20` and `21`. -/
structure Held (M : Final.Machine) (b N K : ℕ) (X : ℕ → ℕ) (h : Heap) (J : ℕ × ℕ × ℕ) (O : Slot → Option Word) (r : Reg → ℕ) (g : Place) : Prop where
  free : r 7 = b + 5 * g.n
  word : r 8 = M.L
  regs : ∀ i w, O i = some w → r (lo i) = tag w ∧ r (hi i) = payOf (adr b g.ψ) w
  most : g.n ≤ N
  full : g.n ≤ g.A.card
  near : ∃ F, Closed F h ∧ F.card ≤ K ∧ (∀ i w, O i = some w → In F w) ∧ ∀ x, 0 < X x → x ∈ F
  few : ∀ x, X x ≤ b
  mode : r 6 = J.1 ∧ r 20 = J.2.1 ∧ r 21 = J.2.2
  none' : ∀ i, ok i = false → O i = none

/-- And the memory `m` holds the heap `h`, where the references of the registers are those of `O` and `X`. -/
structure Own (M : Final.Machine) (b N K : ℕ) (X : ℕ → ℕ) (h : Heap) (J : ℕ × ℕ × ℕ) (O : Slot → Option Word) (r : Reg → ℕ) (m : ℕ → ℕ) (g : Place) : Prop
    extends Held M b N K X h J O r g where
  mem : Counted M b h (roots X O) g (r 9) m

end RangeLIS.Ram.Rc
