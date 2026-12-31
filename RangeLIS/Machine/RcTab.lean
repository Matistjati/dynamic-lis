import RangeLIS.Machine.RcTable

/-!
# A table that the kernel can check

`Tab`: a heap as a binary tree, so that the kernel finds the pair with a given address in few steps. Each pair comes with the address of a pair that refers to it. `Tab.good` is a computation with the
result `true` or `false`; `Tab.table`: if it is `true`, and the two words stand for `init` and `prog`, then the heap is a `Table`.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Tree)
open RangeLIS.Machine.Sim (Rep)
open RangeLIS.Machine (V)

/-- `up` is the address of a pair that refers to `(u, v)`; `k` is the number of pairs in `a`. -/
inductive Tab where
  | leaf (u v : Word) (up : ℕ)
  | node (k : ℕ) (a b : Tab)

namespace Tab

def list : Tab → List (Word × Word)
  | leaf u v _ => [(u, v)]
  | node _ a b => a.list ++ b.list

def heap (t : Tab) : Heap := t.list.toArray

/-! By the recursor, so that the kernel can compute them. -/

noncomputable def size (t : Tab) : ℕ := Tab.rec (fun _ _ _ => 1) (fun _ _ _ x y => Nat.add x y) t

noncomputable def ok (t : Tab) : Bool := Tab.rec (fun _ _ _ => true) (fun k a _ x y => and (Nat.beq (size a) k) (and x y)) t

noncomputable def get (t : Tab) : ℕ → Option (Word × Word) :=
  Tab.rec (motive := fun _ => ℕ → Option (Word × Word)) (fun u v _ i => cond (Nat.beq i 0) (some (u, v)) none) (fun k _ _ f g i => cond (Nat.blt i k) (f i) (g (Nat.sub i k))) t

noncomputable def all (p : ℕ → Word → Word → ℕ → Bool) (t : Tab) : ℕ → Bool :=
  Tab.rec (motive := fun _ => ℕ → Bool) (fun u v q o => p o u v q) (fun k _ _ f g o => and (f o) (g (Nat.add o k))) t

/-- `w` is a number, or an address below `a`. -/
def lt (w : Word) (a : ℕ) : Bool := match w with
  | .num _ => true
  | .ptr k => Nat.blt k a

def is (w : Word) (a : ℕ) : Bool := match w with
  | .num _ => false
  | .ptr k => Nat.beq k a

def refers (e : Option (Word × Word)) (a : ℕ) : Bool := match e with
  | some (u, v) => or (is u a) (is v a)
  | none => false

noncomputable def check (t : Tab) (i j a : ℕ) (u v : Word) (q : ℕ) : Bool := and (and (lt u a) (lt v a)) (or (Nat.beq a i) (or (Nat.beq a j) (refers (get t q) a)))

noncomputable def good (t : Tab) (i j : ℕ) : Bool := and (ok t) (all (check t i j) t 0)

variable {t : Tab} {i j a k : ℕ} {u v w : Word} {x y : V}

theorem size_eq : ∀ t : Tab, t.size = t.list.length
  | leaf _ _ _ => rfl
  | node k a b => by
    change Nat.add a.size b.size = _
    rw [size_eq a, size_eq b, list, List.length_append]; rfl

theorem ok_node {a b : Tab} (h : (node k a b).ok = true) : a.list.length = k ∧ a.ok = true ∧ b.ok = true := by
  change and (Nat.beq a.size k) (and a.ok b.ok) = true at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨(size_eq a).symm.trans (Nat.eq_of_beq_eq_true h.1), h.2⟩

theorem get_list : ∀ {t : Tab}, t.ok = true → ∀ i, t.list[i]? = t.get i
  | leaf u v q, _, 0 => rfl
  | leaf u v q, _, i + 1 => rfl
  | node k a b, h, i => by
    obtain ⟨h1, h2, h3⟩ := ok_node h
    change _ = cond (Nat.blt i k) (a.get i) (b.get (i - k))
    rw [list]
    cases e : Nat.blt i k with
    | true => rw [cond_true, List.getElem?_append_left (by rw [h1]; exact Nat.le_of_ble_eq_true e), get_list h2]
    | false =>
      have : ¬ i < k := fun c => by rw [show Nat.blt i k = true from Nat.ble_eq_true_of_le c] at e; cases e
      rw [cond_false, List.getElem?_append_right (by omega), get_list h3, h1]

theorem all_list {p : ℕ → Word → Word → ℕ → Bool} : ∀ {t : Tab} {o : ℕ}, t.ok = true → t.all p o = true → ∀ i u v, t.list[i]? = some (u, v) → ∃ q, p (o + i) u v q = true
  | leaf u v q, o, _, h, 0, _, _, e => by cases e; exact ⟨q, h⟩
  | leaf u v q, o, _, h, i + 1, _, _, e => by cases e
  | node k a b, o, g, h, i, u, v, e => by
    obtain ⟨h1, h2, h3⟩ := ok_node g
    change and (a.all p o) (b.all p (o + k)) = true at h
    rw [Bool.and_eq_true] at h
    rw [list] at e
    by_cases c : i < k
    · rw [List.getElem?_append_left (by omega)] at e
      exact all_list h2 h.1 i u v e
    · rw [List.getElem?_append_right (by omega)] at e
      obtain ⟨q, hq⟩ := all_list h3 h.2 _ u v e
      exact ⟨q, by rwa [show o + k + (i - a.list.length) = o + i by omega] at hq⟩

theorem lt_iff (h : lt w a = true) : ∀ k, w = .ptr k → k < a := by rintro k rfl; exact Nat.le_of_ble_eq_true h

theorem is_one (h : is w a = true) : 0 < one w a := by
  cases w with
  | num z => cases h
  | ptr k => exact one_pos.2 (by rw [Nat.eq_of_beq_eq_true h])

theorem good_ok (h : t.good i j = true) : t.ok = true := ((Bool.and_eq_true _ _).mp h).1

/-- **A checked table.** -/
theorem table {init prog : Tree} (h : t.good i j = true) (r1 : Rep t.heap (.ptr i) init.val) (r2 : Rep t.heap (.ptr j) prog.val) : Table t.heap (.ptr i) (.ptr j) init prog := by
  have g := good_ok h
  have al := all_list g ((Bool.and_eq_true _ _).mp h).2
  have ck : ∀ (a : ℕ) (u v : Word), t.heap[a]? = some (u, v) → ∃ q, t.check i j a u v q = true := fun a u v e => by
    obtain ⟨q, hq⟩ := al a u v (by simpa [heap] using e)
    exact ⟨q, by rwa [Nat.zero_add] at hq⟩
  refine ⟨r1, r2, fun a u v e => ?_, fun a ha => ?_⟩
  · obtain ⟨q, hq⟩ := ck a u v e
    unfold check at hq
    rw [Bool.and_eq_true, Bool.and_eq_true] at hq
    exact ⟨lt_iff hq.1.1, lt_iff hq.1.2⟩
  · obtain ⟨q, hq⟩ := ck a _ _ (Array.getElem?_eq_getElem ha)
    unfold check at hq
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hq
    obtain hq | hq | hq := hq.2
    · exact .inl (by rw [Nat.eq_of_beq_eq_true hq])
    · exact .inr (.inl (by rw [Nat.eq_of_beq_eq_true hq]))
    · refine .inr (.inr ⟨q, ?_⟩)
      have e : t.heap[q]? = t.get q := by rw [← get_list g]; simp [heap]
      unfold kids
      rw [e]
      unfold refers at hq
      split at hq
      · rename_i e'
        rw [e']
        rw [Bool.or_eq_true] at hq
        change 0 < one _ a + one _ a
        obtain hq | hq := hq <;> have := is_one hq <;> omega
      · cases hq

/-! ### Words of the table -/

theorem rep_num (t : Tab) (z : ℤ) : Rep t.heap (.num z) (.int z) := rfl

/-- The kernel computes `t.get i`. -/
theorem rep_pair (t : Tab) (g : t.ok = true) (i : ℕ) (u v : Word) (x y : V) (e : t.get i = some (u, v)) (r1 : Rep t.heap u x) (r2 : Rep t.heap v y) : Rep t.heap (.ptr i) (.pair x y) :=
  ⟨i, u, v, rfl, by rw [← e, ← get_list g]; simp [heap], r1, r2⟩

end Tab

end RangeLIS.Ram.Rc
