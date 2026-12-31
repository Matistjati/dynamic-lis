import Mathlib.Tactic.Ring

/-!
# A small machine on immutable pairs: the machine and its running times

A value `V` is an integer or a pair. Programs are values too. The registers hold: the program that is running, its argument, and the stack.
One step looks at a constant number of pairs and makes at most three. `Statement.lean` has the same machine on a heap of pairs with addresses; `HeapStep.lean` compares the two.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

/-- A word: an integer, or a pointer to a pair of words. -/
inductive V where
  | int (z : ℤ)
  | pair (a b : V)
  deriving DecidableEq, Inhabited

/-- What is fixed during a run: the word size `L`, which integers fit into a word, and the tape (there is no result outside it). `W` is not a part of the
machine: it is the time that a step of a counted program may take, up to a constant; and at most `lim` steps are counted. Numbers up to `2 ^ (L - 1)` must fit, so
"less than `2 ^ L`" is allowed: that is the machine of `Statement.lean` (`HeapMatch.lean`). `word` is what instruction 10 returns: the word size of the machine. It is `L`, except
in proofs that compare a run with one where larger numbers fit. -/
structure Setting where
  L : ℕ
  W : ℕ
  lim : ℕ
  one : 1 ≤ W
  lim_pos : 1 ≤ lim
  lim_le : lim ≤ 2 ^ (L - 1)
  fits : ℤ → Bool
  tape : ℕ → Option ℤ
  pos : 1024 ≤ L
  small : ∀ z : ℤ, z.natAbs ≤ 2 ^ (L - 1) → fits z
  down : ∀ y z : ℤ, y.natAbs ≤ z.natAbs → fits z → fits y
  word : ℕ := L

/-- An integer result; no result if it does not fit into a word. -/
def Setting.put (σ : Setting) (z : ℤ) : Option V := if σ.fits z then some (.int z) else none

/-- The primitive operations on the argument. -/
def op (σ : Setting) : ℕ → V → Option V
  | 0, x => some x
  | 1, .pair a _ => some a
  | 2, .pair _ b => some b
  | 3, .pair (.int a) (.int b) => σ.put (a + b)
  | 4, .pair (.int a) (.int b) => σ.put (a - b)
  | 5, .pair (.int a) (.int b) => σ.put (a * b)
  | 6, .pair (.int a) (.int b) => σ.put (a / b)
  | 7, .pair (.int a) (.int b) => some (.int (if a < b then 1 else 0))
  | 8, .pair (.int a) (.int b) => some (.int (if a = b then 1 else 0))
  | 9, .int a => (σ.tape a.toNat).map .int
  | 10, _ => some (.int σ.word)
  | _, _ => none

/-- The registers. `run c x s`: program `c` works on `x`; `ret x s`: a program has returned `x`; `s` is what is to be done afterwards. -/
inductive State where
  | run (c x s : V)
  | ret (x s : V)
  | trap

open V State

/-- One step. -/
def step (σ : Setting) : State → State
  | run (pair (int (.ofNat 0)) v) _ s => ret v s
  | run (pair (int (.ofNat 1)) (pair a b)) x s => run a x (pair (pair (int 0) b) s)
  | run (pair (int (.ofNat 2)) (pair a b)) x s => run a x (pair (pair (int 1) (pair b x)) s)
  | run (pair (int (.ofNat 3)) (pair a b)) (pair t y) s => if t = int 0 then run b y s else run a y s
  | run (pair (int (.ofNat 4)) _) (pair (pair c e) y) s => run c (pair (pair c e) y) s
  | run (pair (int (.ofNat 5)) (int (.ofNat o))) x s => match op σ o x with | some v => ret v s | none => trap
  | run _ _ _ => trap
  | ret v (pair (pair (int (.ofNat 0)) b) s) => run b v s
  | ret v (pair (pair (int (.ofNat 1)) (pair b x)) s) => run b x (pair (pair (int 2) v) s)
  | ret v (pair (pair (int (.ofNat 2)) u) s) => ret (pair u v) s
  | ret v s => ret v s
  | trap => trap

/-! ### Programs -/

/-- Return the constant `v`. -/
def quote (v : V) : V := pair (int 0) v
/-- `a`, then `b` on its result. -/
def seq (a b : V) : V := pair (int 1) (pair a b)
/-- The results of `a` and `b` on the same argument. -/
def both (a b : V) : V := pair (int 2) (pair a b)
/-- The argument is `(t, y)`: `b` on `y` if `t` is zero, `a` on `y` otherwise. -/
def branch (a b : V) : V := pair (int 3) (pair a b)
/-- The argument is `((c, e), y)`: `c` on the whole argument. -/
def call : V := pair (int 4) (int 0)
def prim (o : ℕ) : V := pair (int 5) (int o)

abbrev ident : V := prim 0
abbrev fst : V := prim 1
abbrev snd : V := prim 2

/-- `c` on `x` returns `v` after at most `t` steps, whatever is to be done afterwards. -/
def Ev (σ : Setting) (c x v : V) (t : ℕ) : Prop := ∀ s, ∃ m ≤ t, (step σ)^[m] (run c x s) = ret v s

variable {σ : Setting} {a b c x y z u v w : V} {t t₁ t₂ : ℕ}

theorem Ev.mono (h : Ev σ c x v t₁) (le : t₁ ≤ t₂) : Ev σ c x v t₂ := fun s => let ⟨m, h1, h2⟩ := h s; ⟨m, h1.trans le, h2⟩

/-- One step, then `m`. -/
theorem iter_succ {α : Type} (f : α → α) (m : ℕ) (q : α) : f^[m + 1] q = f^[m] (f q) := Function.iterate_succ_apply f m q

theorem iter_add {α : Type} (f : α → α) {m n : ℕ} {q r s : α} (h : f^[m] q = r) (h' : f^[n] r = s) : f^[m + n] q = s := by
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

theorem Ev.quote (v x : V) : Ev σ (quote v) x v 1 := fun _ => ⟨1, le_rfl, rfl⟩

theorem Ev.seq (h : Ev σ a x y t₁) (h' : Ev σ b y z t₂) : Ev σ (seq a b) x z (t₁ + t₂ + 2) := fun s => by
  obtain ⟨m, l, e⟩ := h (V.pair (V.pair (int 0) b) s)
  obtain ⟨m', l', e'⟩ := h' s
  refine ⟨m + (m' + 1) + 1, by omega, ?_⟩
  rw [iter_succ]
  exact iter_add _ (r := ret y (V.pair (V.pair (int 0) b) s)) e (by rw [iter_succ]; exact e')

theorem Ev.both (h : Ev σ a x u t₁) (h' : Ev σ b x v t₂) : Ev σ (both a b) x (V.pair u v) (t₁ + t₂ + 3) := fun s => by
  obtain ⟨m, l, e⟩ := h (V.pair (V.pair (int 1) (V.pair b x)) s)
  obtain ⟨m', l', e'⟩ := h' (V.pair (V.pair (int 2) u) s)
  refine ⟨m + (m' + 1 + 1) + 1, by omega, ?_⟩
  rw [iter_succ]
  refine iter_add _ (r := ret u (V.pair (V.pair (int 1) (V.pair b x)) s)) e ?_
  rw [iter_succ]
  exact iter_add _ (r := ret v (V.pair (V.pair (int 2) u) s)) e' rfl

theorem Ev.branch_true (ne : u ≠ int 0) (h : Ev σ a y v t) : Ev σ (branch a b) (V.pair u y) v (t + 1) := fun s => by
  obtain ⟨m, l, e⟩ := h s
  refine ⟨m + 1, by omega, ?_⟩
  rw [iter_succ, ← e]
  exact congrArg _ (ite_eq_right ne)

theorem Ev.branch_false (h : Ev σ b y v t) : Ev σ (branch a b) (V.pair (int 0) y) v (t + 1) := fun s => by
  obtain ⟨m, l, e⟩ := h s
  refine ⟨m + 1, by omega, ?_⟩
  rw [iter_succ, ← e]
  exact congrArg _ (ite_eq_left rfl)

theorem Ev.call {e : V} (h : Ev σ c (V.pair (V.pair c e) y) v t) : Ev σ call (V.pair (V.pair c e) y) v (t + 1) := fun s => by
  obtain ⟨m, l, e⟩ := h s
  exact ⟨m + 1, by omega, by rw [iter_succ, ← e]; rfl⟩

theorem Ev.prim {o : ℕ} (h : op σ o x = some v) : Ev σ (prim o) x v 1 := fun s => ⟨1, le_rfl, by
  change (match op σ o x with | some v => ret v s | none => trap) = _
  rw [h]⟩

theorem Ev.fst : Ev σ fst (V.pair a b) a 1 := Ev.prim rfl
theorem Ev.snd : Ev σ snd (V.pair a b) b 1 := Ev.prim rfl
theorem Ev.ident : Ev σ ident x x 1 := Ev.prim rfl

/-- Integer operations. -/
theorem Ev.arith {o : ℕ} {p q r : ℤ} (h : Ev σ a x (V.pair (int p) (int q)) t) (e : op σ o (V.pair (int p) (int q)) = some (int r)) :
    Ev σ (Machine.seq a (Machine.prim o)) x (int r) (t + 3) := (h.seq (Ev.prim e)).mono (by omega)

theorem Setting.put_fits {z : ℤ} (h : σ.fits z) : σ.put z = some (int z) := ite_eq_left h

/-- The way to a part of the argument: `false` for the first component. -/
def path : List Bool → V
  | [] => ident
  | [false] => fst
  | [true] => snd
  | false :: p => seq fst (path p)
  | true :: p => seq snd (path p)

def V.at : List Bool → V → V
  | [], x => x
  | false :: p, .pair a _ => a.at p
  | true :: p, .pair _ b => b.at p
  | _ :: _, x => x

/-- Is there something at the end of the way? -/
def V.has : List Bool → V → Bool
  | [], _ => true
  | false :: p, .pair a _ => a.has p
  | true :: p, .pair _ b => b.has p
  | _ :: _, .int _ => false

theorem Ev.path : ∀ (p : List Bool) (x : V), x.has p = true → Ev σ (path p) x (x.at p) (3 * p.length + 1)
  | [], _, _ => Ev.ident
  | [false], .pair _ _, _ => Ev.fst.mono (by simp)
  | [true], .pair _ _, _ => Ev.snd.mono (by simp)
  | false :: q :: p, .pair a _, h => (Ev.fst.seq (Ev.path (q :: p) a h)).mono (by simp; omega)
  | true :: q :: p, .pair _ b, h => (Ev.snd.seq (Ev.path (q :: p) b h)).mono (by simp; omega)
  | false :: _, .int _, h => absurd h (by simp [V.has])
  | true :: _, .int _, h => absurd h (by simp [V.has])

end RangeLIS.Machine
