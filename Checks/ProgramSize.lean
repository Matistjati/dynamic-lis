import RangeLIS.Machine.RcMain
import RangeLIS.Machine.RcFill
import RangeLIS.Machine.RamMain
import RangeLIS.Machine.RamMainWhole

/-!
# The length of a RAM program that is made from a table, and its largest `const`

`len_fill`: the length does not depend on the numbers that are filled in.
-/

set_option autoImplicit false

open RangeLIS.Ram RangeLIS.Ram.Rc RangeLIS.Final

namespace RangeLIS.Checks.ProgramSize

/-- All numbers in `const` are at most `K`. -/
def allLe (K : ℕ) : Cmd → Prop
  | .op (.const _ n) => n ≤ K
  | .op _ => True
  | .skip => True
  | .halt => True
  | .seq c d => allLe K c ∧ allLe K d
  | .ifEq _ _ c d => allLe K c ∧ allLe K d
  | .ifLt _ _ c d => allLe K c ∧ allLe K d

/-- The number `K` is in a `const`. -/
def has (K : ℕ) : Cmd → Prop
  | .op (.const _ n) => n = K
  | .op _ => False
  | .skip => False
  | .halt => False
  | .seq c d => has K c ∨ has K d
  | .ifEq _ _ c d => has K c ∨ has K d
  | .ifLt _ _ c d => has K c ∨ has K d

instance decLe (K : ℕ) : ∀ c, Decidable (allLe K c)
  | .op i => by cases i <;> unfold allLe <;> infer_instance
  | .skip => .isTrue trivial
  | .halt => .isTrue trivial
  | .seq c d => @instDecidableAnd _ _ (decLe K c) (decLe K d)
  | .ifEq _ _ c d => @instDecidableAnd _ _ (decLe K c) (decLe K d)
  | .ifLt _ _ c d => @instDecidableAnd _ _ (decLe K c) (decLe K d)

instance decHas (K : ℕ) : ∀ c, Decidable (has K c)
  | .op i => by cases i <;> unfold has <;> infer_instance
  | .skip => .isFalse not_false
  | .halt => .isFalse not_false
  | .seq c d => @instDecidableOr _ _ (decHas K c) (decHas K d)
  | .ifEq _ _ c d => @instDecidableOr _ _ (decHas K c) (decHas K d)
  | .ifLt _ _ c d => @instDecidableOr _ _ (decHas K c) (decHas K d)

theorem allLe_code {K : ℕ} {d : Reg} {n : ℕ} : ∀ (c : Cmd) (p : ℕ), allLe K c → Instr.const d n ∈ c.code p → n ≤ K
  | .op i, _, k, h => by simp only [Cmd.code, List.mem_singleton] at h; subst h; exact k
  | .skip, _, _, h => by simp [Cmd.code] at h
  | .halt, _, _, h => by simp [Cmd.code] at h
  | .seq c e, p, k, h => by
    simp only [Cmd.code, List.mem_append] at h
    exact h.elim (allLe_code c _ k.1) (allLe_code e _ k.2)
  | .ifEq _ _ c e, p, k, h => by
    simp only [Cmd.code, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at h
    exact h.elim (allLe_code e _ k.2) (allLe_code c _ k.1)
  | .ifLt _ _ c e, p, k, h => by
    simp only [Cmd.code, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at h
    exact h.elim (allLe_code e _ k.2) (allLe_code c _ k.1)

theorem has_code {K : ℕ} : ∀ (c : Cmd) (p : ℕ), has K c → ∃ d, Instr.const d K ∈ c.code p
  | .op i, _, h => by cases i <;> first | exact h.elim | exact ⟨_, List.mem_singleton.2 (by rw [show _ = K from h])⟩
  | .skip, _, h => h.elim
  | .halt, _, h => h.elim
  | .seq c e, p, h => by
    simp only [Cmd.code, List.mem_append]
    exact h.elim (fun h => (has_code c p h).imp fun _ => .inl) fun h => (has_code e _ h).imp fun _ => .inr
  | .ifEq _ _ c e, p, h => by
    simp only [Cmd.code, List.mem_append, List.mem_cons, reduceCtorEq, false_or]
    exact h.elim (fun h => (has_code c _ h).imp fun _ => .inr) fun h => (has_code e _ h).imp fun _ => .inl
  | .ifLt _ _ c e, p, h => by
    simp only [Cmd.code, List.mem_append, List.mem_cons, reduceCtorEq, false_or]
    exact h.elim (fun h => (has_code c _ h).imp fun _ => .inr) fun h => (has_code e _ h).imp fun _ => .inl

/-! A sum or a maximum over a table, by the recursor. -/
noncomputable def foldT (f : Word → Word → ℕ) (g : ℕ → ℕ → ℕ) (t : Tab) : ℕ := Tab.rec (fun u v _ => f u v) (fun _ _ _ x y => g x y) t

theorem len_append : ∀ l l' : List (Word × Word), (imageC (l ++ l')).len = (imageC l).len + (imageC l').len
  | [], l' => by simp [imageC, Cmd.len]
  | (u, v) :: l, l' => by simp only [List.cons_append, imageC, Cmd.len, len_append l l']; omega

theorem len_image : ∀ t : Tab, (imageC t.list).len = foldT (fun u v => (pairC u v).len) Nat.add t
  | .leaf u v _ => by simp [Tab.list, imageC, Cmd.len, foldT]
  | .node k a b => by rw [Tab.list, len_append, len_image a, len_image b]; rfl

/-- Greatest value over the table. -/
theorem le_image {K : ℕ} : ∀ t : Tab, foldT (fun u v => if allLe K (pairC u v) then 1 else 0) Nat.mul t = 1 → ∀ x ∈ t.list, allLe K (pairC x.1 x.2)
  | .leaf u v _, h, x, m => by
    rw [Tab.list, List.mem_singleton] at m; subst m
    by_contra no
    exact absurd h (by change (if _ then 1 else 0) ≠ 1; rw [ite_eq_right no]; decide)
  | .node k a b, h, x, m => by
    have h : foldT _ Nat.mul a * foldT _ Nat.mul b = 1 := h
    rw [Tab.list, List.mem_append] at m
    exact m.elim (le_image a (Nat.eq_one_of_mul_eq_one_right h) x) (le_image b (Nat.eq_one_of_mul_eq_one_left h) x)

theorem allLe_list {K : ℕ} : ∀ l : List (Word × Word), (∀ x ∈ l, allLe K (pairC x.1 x.2)) → allLe K (imageC l)
  | [], _ => trivial
  | (u, v) :: l, h => ⟨h _ List.mem_cons_self, allLe_list l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem has_image {K : ℕ} : ∀ t : Tab, foldT (fun u v => if has K (pairC u v) then 1 else 0) Nat.max t = 1 → ∃ x ∈ t.list, has K (pairC x.1 x.2)
  | .leaf u v _, h => by
    refine ⟨(u, v), List.mem_singleton.2 rfl, ?_⟩
    by_contra no
    exact absurd h (by change (if _ then 1 else 0) ≠ 1; rw [ite_eq_right no]; decide)
  | .node k a b, h => by
    have h : max (foldT _ Nat.max a) (foldT _ Nat.max b) = 1 := h
    have : foldT (fun u v => if has K (pairC u v) then 1 else 0) Nat.max a = 1 ∨ foldT (fun u v => if has K (pairC u v) then 1 else 0) Nat.max b = 1 := by omega
    rw [Tab.list]
    exact this.elim (fun h => (has_image a h).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩) fun h => (has_image b h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem has_list {K : ℕ} : ∀ (l : List (Word × Word)) (x), x ∈ l → has K (pairC x.1 x.2) → has K (imageC l)
  | (u, v) :: l, x, m, h => (List.mem_cons.1 m).elim (fun e => by subst e; exact .inl h) fun m => .inr (has_list l x m h)

theorem toList (t : Tab) : t.heap.toList = t.list := rfl

/-- The length of a RAM program, by parts: the table, the two roots, and the rest with an empty table. -/
theorem ram_length (t : Tab) (c p : Word) (two : Bool) : (ram t.heap c p two).length + (rootC 0 1 (.num 0)).len + (rootC 28 29 (.num 0)).len =
    foldT (fun u v => (pairC u v).len) Nat.add t + (rootC 0 1 c).len + (rootC 28 29 p).len + (ram #[] (.num 0) (.num 0) two).length := by
  have e : (imageC (#[] : Heap).toList).len = 0 := rfl
  simp only [ram, loop, List.length_append, Cmd.length_code, whole, main, boot, coldC, isC, Cmd.len, e, toList, len_image, List.length_singleton]
  omega

/-! The number of pairs. -/
theorem pairs (t : Tab) : t.heap.size = foldT (fun _ _ => 1) Nat.add t := by
  have : ∀ t : Tab, t.list.length = foldT (fun _ _ => 1) Nat.add t := fun t => by
    induction t with
    | leaf => rfl
    | node k a b ha hb => rw [Tab.list, List.length_append, ha, hb]; rfl
  exact this t

set_option maxHeartbeats 2000000 in
theorem le_whole {K : ℕ} {two : Bool} (t : Tab) {c p : Word} (h1 : allLe K (imageC t.list)) (h2 : allLe K (rootC 0 1 c)) (h3 : allLe K (rootC 28 29 p)) (h4 : allLe K (whole (coldC #[] (.num 0) (.num 0)) two)) :
    allLe K (whole (coldC t.heap c p) two) := by
  cases two <;> simp only [whole, main, boot, coldC, isC, allLe] at h4 ⊢ <;>
  simp only [h4, h2, h3, toList, h1, and_self, and_true, true_and]

set_option maxHeartbeats 2000000 in
theorem has_whole {K : ℕ} {two : Bool} (t : Tab) {c p : Word} (h : has K (imageC t.list) ∨ has K (rootC 28 29 p)) : has K (whole (coldC t.heap c p) two) := by
  cases two <;> simp only [whole, main, boot, coldC, isC, has, toList] <;>
  rcases h with h | h <;> simp only [h, true_or, or_true]

theorem most_ram {K : ℕ} {two : Bool} (t : Tab) {c p : Word} (h1 : allLe K (imageC t.list)) (h2 : allLe K (rootC 0 1 c)) (h3 : allLe K (rootC 28 29 p)) (h4 : allLe K (whole (coldC #[] (.num 0) (.num 0)) two))
    (h5 : has K (imageC t.list) ∨ has K (rootC 28 29 p)) : (∀ d n, Instr.const d n ∈ ram t.heap c p two → n ≤ K) ∧ ∃ d, Instr.const d K ∈ ram t.heap c p two :=
  ⟨fun _ _ hn => (List.mem_append.1 hn).elim (allLe_code _ 0 (le_whole _ h1 h2 h3 h4)) (fun h => by cases List.mem_singleton.1 h),
    (has_code _ 0 (has_whole t h5)).imp fun _ => List.mem_append_left _⟩

/-- The length of the part for the table does not depend on the numbers in it. -/
theorem len_fill (f : ℤ → ℤ) : ∀ t : Tab, foldT (fun u v => (pairC u v).len) Nat.add (t.fill f) = foldT (fun u v => (pairC u v).len) Nat.add t
  | .leaf u v _ => by cases u <;> cases v <;> rfl
  | .node k a b => by
    change Nat.add (foldT _ Nat.add (a.fill f)) (foldT _ Nat.add (b.fill f)) = Nat.add (foldT _ Nat.add a) (foldT _ Nat.add b)
    rw [len_fill f a, len_fill f b]

end RangeLIS.Checks.ProgramSize

/-!
# The length of the two RAM programs, and the largest number in a `const`

Theorems about `First.program` and `Second.program` that the kernel checks: the number of instructions, the number of pairs in the table, and the largest number in a `const` (jump targets are numbers too, and can be larger).
The sums over the table are computed by the kernel (`decide +kernel`); the lemmas of `Checks/ProgramSize.lean` connect them with the program. Nothing depends on this file. `scripts/run_ram.sh` compares the lengths with those of the exported files.
It needs about 21 GB and 3 minutes.
-/

set_option autoImplicit false

open RangeLIS.Ram RangeLIS.Ram.Rc RangeLIS.Final

namespace RangeLIS.Checks.ProgramSize

/-- **The length of the first program.** -/
theorem first_length : First.program.length = 314001 := by
  have h := ram_length First.tab (.ptr First.initAt) (.ptr First.progAt) true
  have h1 : foldT (fun u v => (pairC u v).len) Nat.add First.tab + (rootC 0 1 (.ptr First.initAt)).len + (rootC 28 29 (.ptr First.progAt)).len + (whole (coldC #[] (.num 0) (.num 0)) true).len + 1 =
    314001 + ((rootC 0 1 (.num 0)).len + (rootC 28 29 (.num 0)).len) := by decide +kernel
  have h2 : (ram #[] (.num 0) (.num 0) true).length = (whole (coldC #[] (.num 0) (.num 0)) true).len + 1 := by simp only [ram, loop, List.length_append, Cmd.length_code, List.length_singleton]
  change (ram First.tab.heap _ _ true).length = _
  omega

/-- **The length of the second program.** -/
theorem second_length : Second.program.length = 736701 := by
  have h := ram_length Second.tab (.ptr Second.initAt) (.ptr Second.progAt) true
  have h1 : foldT (fun u v => (pairC u v).len) Nat.add Second.tab + (rootC 0 1 (.ptr Second.initAt)).len + (rootC 28 29 (.ptr Second.progAt)).len + (whole (coldC #[] (.num 0) (.num 0)) true).len + 1 =
    736701 + ((rootC 0 1 (.num 0)).len + (rootC 28 29 (.num 0)).len) := by decide +kernel
  have h2 : (ram #[] (.num 0) (.num 0) true).length = (whole (coldC #[] (.num 0) (.num 0)) true).len + 1 := by simp only [ram, loop, List.length_append, Cmd.length_code, List.length_singleton]
  change (ram Second.tab.heap _ _ true).length = _
  omega

theorem first_pairs : First.tab.heap.size = 13054 := (pairs _).trans (by decide +kernel)
theorem second_pairs : Second.tab.heap.size = 30742 := (pairs _).trans (by decide +kernel)

set_option maxHeartbeats 0 in
/-- **The largest number in a `const` of the first program.** -/
theorem first_most : (∀ d n, Instr.const d n ∈ First.program → n ≤ 65269) ∧ ∃ d, Instr.const d (65269) ∈ First.program :=
  most_ram First.tab (allLe_list _ (le_image _ (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))

set_option maxHeartbeats 0 in
/-- **The largest number in a `const` of the second program.** -/
theorem second_most : (∀ d n, Instr.const d n ∈ Second.program → n ≤ 2 ^ 301) ∧ ∃ d, Instr.const d (2 ^ 301) ∈ Second.program :=
  most_ram Second.tab (allLe_list _ (le_image _ (by decide +kernel))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (.inl ((has_image Second.tab (by decide +kernel)).elim fun x h => has_list _ x h.1 h.2))

end RangeLIS.Checks.ProgramSize

open RangeLIS.Checks.ProgramSize

#check @first_length
#check @second_length
#check @first_pairs
#check @second_pairs
#check @first_most
#check @second_most
#print axioms first_length
#print axioms second_length
#print axioms first_pairs
#print axioms second_pairs
#print axioms first_most
#print axioms second_most
