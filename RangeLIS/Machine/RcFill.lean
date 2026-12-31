import RangeLIS.Machine.RcTab

/-!
# A table with numbers that are filled in

`Tab.fill f t`: the table `t` with `f z` in place of every number `z`. The addresses stay, so what the kernel checks for `t` holds for `t.fill f` too (`good_fill`), for every `f`. With `f = mark K e a c` one closed
table with four marks is the table of a program with four numbers `K`, `e`, `a`, `c`. `fill_pair`: one step of the proof that an address of the filled table stands for a value; its computation is about `t` only.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Tree)
open RangeLIS.Machine.Sim (Rep)
open RangeLIS.Machine (V)

/-- `f z` in place of a number `z`. -/
def fillW (f : ℤ → ℤ) : Word → Word
  | .num z => .num (f z)
  | .ptr k => .ptr k

/-- The numbers `10 ^ 9 + 1, …, 10 ^ 9 + 4` are marks for `K`, `e`, `a`, `c`; all other numbers stay. -/
def mark (K e a c : ℕ) : ℤ → ℤ
  | .ofNat n => cond (Nat.ble n 1000000000) (.ofNat n) (cond (Nat.beq n 1000000001) (.ofNat K) (cond (Nat.beq n 1000000002) (.ofNat e) (cond (Nat.beq n 1000000003) (.ofNat a) (cond (Nat.beq n 1000000004) (.ofNat c) (.ofNat n)))))
  | .negSucc n => .negSucc n

namespace Tab

variable {t : Tab} {f : ℤ → ℤ} {i j k : ℕ} {u v : Word} {x y : V}

/-- By the recursor, so that the kernel can compute it. -/
noncomputable def fill (f : ℤ → ℤ) (t : Tab) : Tab := Tab.rec (fun u v up => .leaf (fillW f u) (fillW f v) up) (fun k _ _ x y => .node k x y) t

theorem size_fill (f : ℤ → ℤ) : ∀ t : Tab, (t.fill f).size = t.size
  | leaf _ _ _ => rfl
  | node k a b => by
    change Nat.add (a.fill f).size (b.fill f).size = Nat.add a.size b.size
    rw [size_fill f a, size_fill f b]

theorem ok_fill (f : ℤ → ℤ) : ∀ t : Tab, (t.fill f).ok = t.ok
  | leaf _ _ _ => rfl
  | node k a b => by
    change and (Nat.beq (a.fill f).size k) (and (a.fill f).ok (b.fill f).ok) = and (Nat.beq a.size k) (and a.ok b.ok)
    rw [size_fill, ok_fill f a, ok_fill f b]

theorem get_fill (f : ℤ → ℤ) : ∀ (t : Tab) (i : ℕ), (t.fill f).get i = (t.get i).map fun p => (fillW f p.1, fillW f p.2)
  | leaf u v _, i => by
    change cond (Nat.beq i 0) _ _ = Option.map _ (cond (Nat.beq i 0) _ _)
    cases Nat.beq i 0 <;> rfl
  | node k a b, i => by
    change cond (Nat.blt i k) ((a.fill f).get i) ((b.fill f).get (Nat.sub i k)) = Option.map _ (cond (Nat.blt i k) (a.get i) (b.get (Nat.sub i k)))
    rw [get_fill f a, get_fill f b]
    cases Nat.blt i k <;> rfl

theorem all_fill {p q : ℕ → Word → Word → ℕ → Bool} (h : ∀ o u v up, p o (fillW f u) (fillW f v) up = q o u v up) : ∀ (t : Tab) (o : ℕ), (t.fill f).all p o = t.all q o
  | leaf u v up, o => h o u v up
  | node k a b, o => by
    change and ((a.fill f).all p o) ((b.fill f).all p (Nat.add o k)) = and (a.all q o) (b.all q (Nat.add o k))
    rw [all_fill h a, all_fill h b]

theorem lt_fill (f : ℤ → ℤ) (w : Word) (a : ℕ) : lt (fillW f w) a = lt w a := by cases w <;> rfl
theorem is_fill (f : ℤ → ℤ) (w : Word) (a : ℕ) : is (fillW f w) a = is w a := by cases w <;> rfl

theorem refers_fill (f : ℤ → ℤ) (e : Option (Word × Word)) (a : ℕ) : refers (e.map fun p => (fillW f p.1, fillW f p.2)) a = refers e a := by
  cases e with
  | none => rfl
  | some p => change or (is (fillW f p.1) a) (is (fillW f p.2) a) = or (is p.1 a) (is p.2 a); rw [is_fill, is_fill]

/-- **The check does not look at the numbers.** -/
theorem good_fill (f : ℤ → ℤ) (t : Tab) (i j : ℕ) : (t.fill f).good i j = t.good i j := by
  unfold good
  rw [ok_fill, all_fill (q := t.check i j) fun o u v up => by unfold check; rw [lt_fill, lt_fill, get_fill, refers_fill]]

theorem fill_num (t : Tab) (f : ℤ → ℤ) (z z' : ℤ) (e : f z = z') : Rep (t.fill f).heap (fillW f (.num z)) (.int z') := congrArg Word.num e

theorem fill_ptr {t : Tab} {f : ℤ → ℤ} {k : ℕ} {x : V} (r : Rep (t.fill f).heap (.ptr k) x) : Rep (t.fill f).heap (fillW f (.ptr k)) x := r

/-- The kernel computes `t.get i`. -/
theorem fill_pair (t : Tab) (f : ℤ → ℤ) (g : t.ok = true) (i : ℕ) (u v : Word) (x y : V) (e : t.get i = some (u, v)) (r1 : Rep (t.fill f).heap (fillW f u) x) (r2 : Rep (t.fill f).heap (fillW f v) y) :
    Rep (t.fill f).heap (.ptr i) (.pair x y) :=
  rep_pair (t.fill f) ((ok_fill f t).trans g) i _ _ x y (by rw [get_fill, e]; rfl) r1 r2

/-- The number of pairs. -/
theorem heap_fill (f : ℤ → ℤ) (t : Tab) : (t.fill f).heap.size = t.heap.size := by
  rw [heap, heap, List.size_toArray, List.size_toArray, ← size_eq, ← size_eq, size_fill]

end Tab

end RangeLIS.Ram.Rc
