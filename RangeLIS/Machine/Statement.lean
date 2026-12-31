import Mathlib

/-!
# The final statements (nothing is proved here)

A program for a small machine keeps the length of a longest strictly increasing subsequence (LIS), of every interval `l … r` of an array, or
of the whole array, while cells are assigned. Everything that a reader must trust is in this file.
-/

set_option autoImplicit false

namespace RangeLIS.Final

/-! ## The machine

A word is a number of at most `L` bits (with a sign) or the address of a pair. A pair is made once and never changed; it gets the next free
address. There are three registers: the program that runs, its argument, and what is to be done afterwards (a list of frames). A program can
follow an address and see that it is not `0`, no more. So it does not matter which addresses pairs have, and a pair that can no longer be
reached can be used again. -/

inductive Word where
  | num (z : ℤ)
  | ptr (a : ℕ)
  deriving DecidableEq

open Word

abbrev Heap := Array (Word × Word)

/-- `L`: the word size. `tape`: words that the program can only read. -/
structure Machine where
  L : ℕ
  tape : List ℕ

/-- `busy`: the program `code` works on `val`. Otherwise it has returned `val`. -/
structure State where
  heap : Heap
  busy : Bool
  code : Word
  val : Word
  stack : Word

def Heap.at (h : Heap) : Word → Option (Word × Word)
  | ptr a => h[a]?
  | num _ => none

def State.get (s : State) (w : Word) : Option (Word × Word) := Heap.at s.heap w

/-- A new pair, and its address. -/
def cons (h : Heap) (u v : Word) : Heap × Word := (h.push (u, v), ptr h.size)

/-- The operations on two numbers: `+`, `-`, `*`, `/` (the remainder is not negative; `a / 0 = 0`), `<`, `=`. -/
def arith : ℤ → ℤ → ℤ → Option ℤ
  | 3, a, b => some (a + b)
  | 4, a, b => some (a - b)
  | 5, a, b => some (a * b)
  | 6, a, b => some (a / b)
  | 7, a, b => some (if a < b then 1 else 0)
  | 8, a, b => some (if a = b then 1 else 0)
  | _, _, _ => none

/-- Instruction `o` on `x`. `0`: nothing; `1`, `2`: the parts of a pair; `9`: read the tape; `10`: the word size; else arithmetic. There is no
result if it does not fit into a word. (For the tape a negative position counts as `0`; its numbers are words in all three theorems.) -/
def prim (M : Machine) (s : State) (o : ℤ) (x : Word) : Option Word :=
  if o = 0 then some x
  else if o = 10 then some (num M.L)
  else if o = 9 then match x with
    | num i => (M.tape[i.toNat]?).map fun z => num z
    | _ => none
  else do
    let (u, v) ← s.get x
    if o = 1 then return u
    if o = 2 then return v
    match u, v with
    | num a, num b => do
      let z ← arith o a b
      if z.natAbs < 2 ^ M.L then return num z else none
    | _, _ => none

/-- **One step.** It reads at most three pairs and makes at most three. `none`: the program is wrong. A program is `(0, v)` return `v`; `(1, (a, b))`
first `a`, then `b` on the result; `(2, (a, b))` the pair of the results of `a` and `b` on the same argument; `(3, (a, b))` on `(t, y)`: `b` on `y`
if `t` is zero, else `a` on `y`; `(4, _)` on `((c, e), y)`: run `c` on this; `(5, o)`: instruction `o`. A frame is `(0, b)`: go on with `b`;
`(1, (b, x))`: now `b` on `x`; `(2, u)`: return the pair of `u` and the result. -/
def step (M : Machine) (s : State) : Option State :=
  if s.busy then do
    let (i, d) ← s.get s.code
    match i with
    | num 0 => return { s with busy := false, val := d }
    | num 1 => do
      let (a, b) ← s.get d
      let (h, f) := cons s.heap (num 0) b
      let (h, k) := cons h f s.stack
      return ⟨h, true, a, s.val, k⟩
    | num 2 => do
      let (a, b) ← s.get d
      let (h, q) := cons s.heap b s.val
      let (h, f) := cons h (num 1) q
      let (h, k) := cons h f s.stack
      return ⟨h, true, a, s.val, k⟩
    | num 3 => do
      let (a, b) ← s.get d
      let (t, y) ← s.get s.val
      return { s with code := if t = num 0 then b else a, val := y }
    | num 4 => do
      let (p, _) ← s.get s.val
      let (c, _) ← s.get p
      return { s with code := c }
    | num 5 => match d with
      | num o => do return { s with busy := false, val := ← prim M s o s.val }
      | _ => none
    | _ => none
  else match s.stack with
    | num _ => some s
    | k => do
      let (f, r) ← s.get k
      let (i, q) ← s.get f
      match i with
      | num 0 => return { s with busy := true, code := q, stack := r }
      | num 1 => do
        let (b, x) ← s.get q
        let (h, f) := cons s.heap (num 2) s.val
        let (h, k) := cons h f r
        return ⟨h, true, b, x, k⟩
      | num 2 =>
        let (h, v) := cons s.heap q s.val
        return ⟨h, false, s.code, v, r⟩
      | _ => none

/-- `t` steps. -/
def steps (M : Machine) : ℕ → State → Option State
  | 0, s => some s
  | t + 1, s => (step M s).bind (steps M t)

/-- At most `S` pairs can be reached from the words `ds`: no more has to be stored to go on with them. (Pairs have no cycles, so a word RAM can count
references, and take a dead pair apart when it needs a new one: `O(1)` steps for each step here, `O(S)` words, addresses below `O(S)`.) -/
def Within (h : Heap) (ds : List Word) (S : ℕ) : Prop :=
  ∃ F : Finset ℕ, F.card ≤ S ∧ (∀ a, ptr a ∈ ds → a ∈ F) ∧ ∀ a ∈ F, ∀ p, h[a]? = some p → ∀ b, p.1 = ptr b ∨ p.2 = ptr b → b ∈ F

/-- The program `p` on `x` has returned `v` after `t` steps, and **at every moment** at most `S` pairs were in use, with those of `p`. A state that has
returned stays as it is, so `t` may also be larger than the true number of steps. -/
def Runs (M : Machine) (S t : ℕ) (h : Heap) (p x : Word) (h' : Heap) (v : Word) : Prop :=
  (∃ c z, steps M t ⟨h, true, p, x, num 0⟩ = some ⟨h', false, c, v, num z⟩) ∧
  ∀ i ≤ t, ∀ s, steps M i ⟨h, true, p, x, num 0⟩ = some s → Within s.heap [p, s.code, s.val, s.stack] S

/-! ## Data -/

/-- A program is a finite tree. -/
inductive Tree where
  | num (z : ℤ)
  | pair (a b : Tree)

def Tree.load : Tree → Heap → Heap × Word
  | .num z, h => (h, .num z)
  | .pair a b, h => let (h, u) := a.load h; let (h, v) := b.load h; cons h u v

/-- All its numbers are words. -/
def Tree.Fits (L : ℕ) : Tree → Prop
  | .num z => z.natAbs < 2 ^ L
  | .pair a b => a.Fits L ∧ b.Fits L

/-- An empty cell is `0`, a cell with `v` is `(v, 0)`. -/
def cell : Option ℤ → Tree
  | none => .num 0
  | some v => .pair (.num v) (.num 0)

def listOf : List Tree → Tree
  | [] => .num 0
  | t :: l => .pair t (listOf l)

/-- `(0, (x, v))`: assign `v` to cell `x`. `(1, (l, r))`: the LIS of the cells `l … r`. -/
inductive Op where
  | assign (x : ℕ) (v : Option ℤ)
  | query (l r : ℕ)

def Op.tree : Op → Tree
  | .assign x v => .pair (.num 0) (.pair (.num x) (cell v))
  | .query l r => .pair (.num 1) (.pair (.num l) (.num r))

/-- In range for `n` cells and for values of size at most `B`. -/
def Op.Ok (n B : ℕ) : Op → Prop
  | .assign x none => x < n
  | .assign x (some v) => x < n ∧ |v| ≤ B
  | .query l r => l ≤ n ∧ r < n

/-! ## The problem -/

/-- The length of a longest strictly increasing subsequence; empty cells do not count. -/
noncomputable def lis (A : List (Option ℤ)) : ℕ :=
  sSup {k | ∃ l : List ℤ, l.Sublist (A.filterMap id) ∧ l.SortedLT ∧ l.length = k}

def update (A : List (Option ℤ)) : Op → List (Option ℤ)
  | .assign x v => A.set x v
  | .query _ _ => A

noncomputable def answer (A : List (Option ℤ)) : Op → ℕ
  | .assign _ _ => 0
  | .query l r => lis ((A.take (r + 1)).drop l)

/-! ## A run

The first program gets the array and returns the first state of the data structure. The second gets the state and an operation and returns the next
state and a number. `policy` chooses the next operation from the numbers returned so far, right or wrong, the last one first; it sees no times. (It
never stops; a claim for every number `s` of operations covers those that do. One with coins is a mixture of these.) -/

/-- What happened at one operation. -/
structure Event where
  op : Op
  out : ℤ
  time : ℕ

/-- `es` is what happens at the next `s` operations, from the state `d`; never more than `S` pairs are in use. -/
def Run (M : Machine) (p : Word) (policy : List ℤ → Op) (S : ℕ) : ℕ → Heap → Word → List ℤ → List Event → Prop
  | 0, _, _, _, es => es = []
  | s + 1, h, d, seen, es =>
    let (h₁, w) := (policy seen).tree.load h
    let (h₂, x) := cons h₁ d w
    ∃ t h' v d' z es', Runs M S t h₂ p x h' v ∧ Heap.at h' v = some (d', num z) ∧ es = ⟨policy seen, z, t⟩ :: es' ∧
      Run M p policy S s h' d' (z :: seen) es'

/-- **A run from the start**: `(array, i)` is given, where `i` has the parameters; preprocessing takes at most `t₀` steps. Only `init` may read `tape₀`, only `prog` `tape`.
Not in the count `S`: the tapes, and the pairs of `prog` while `init` runs (a constant number). -/
def Play (L : ℕ) (tape₀ tape : List ℕ) (init prog i : Tree) (A : List (Option ℤ)) (policy : List ℤ → Op) (t₀ S s : ℕ) (es : List Event) : Prop :=
  init.Fits L ∧ prog.Fits L ∧ i.Fits L ∧
  let (h, c) := init.load #[]
  let (h, p) := prog.load h
  let (h, x) := (Tree.pair (listOf (A.map cell)) i).load h
  ∃ h' d, Runs ⟨L, tape₀⟩ S t₀ h c x h' d ∧ Run ⟨L, tape⟩ p policy S s h' d [] es

/-- All answers are right. -/
def Correct (ans : List (Option ℤ) → Op → ℕ) : List (Option ℤ) → List Event → Prop
  | _, [] => True
  | A, e :: es => e.out = ans (update A e.op) e.op ∧ Correct ans (update A e.op) es

def Op.isAssign : Op → Bool
  | .assign _ _ => true
  | .query _ _ => false

/-- Every assignment takes at most `t` steps, every query at most `q`. -/
def Each (t q : ℕ) (es : List Event) : Prop := ∀ e ∈ es, e.time ≤ if e.op.isAssign then t else q

/-- Every query takes at most `t` steps, and in **every prefix** the assignments take together at most `t` times their number. -/
def Amortised (t : ℕ) (es : List Event) : Prop :=
  (∀ e ∈ es, e.op.isAssign = false → e.time ≤ t) ∧
  ∀ k, let us := (es.take k).filter (·.op.isAssign); (us.map Event.time).sum ≤ us.length * t

/-! ## The theorems

`bits` is about `log₂ (n + B)`, and the word size is a constant times `bits`. The bounds have a factor `b`; in the first theorem `b = C · bits`. So for values of size `2 ^ n` this factor is not small. All constants are chosen before `n`, `B`, the array and the
policy. The programs can read their word size; so in the first theorem they can know `a`, but not `ε`. `l … r` has both ends, and is empty for `l > r`; an
assignment returns `0`. -/

/-- The number of bits of `n + B + 1`. -/
def bits (n B : ℕ) : ℕ := Nat.log2 (n + B + 1) + 1

/-- **First theorem.** Range LIS, deterministic, for every `α` between `0` and `1`: assignments in `n^(1 - α + ε)` steps and queries in `n^(α + ε)`,
after preprocessing in `n^(1 + ε)` steps and with so much space, all times **one** factor `C · bits`, for at most `n ^ a` operations on
words of `(1000 + 2 a) · bits` bits. **There is one pair of programs for all `a`, `ε`, `α`, `n` and `B`**; `C` depends only on `a` and `ε`. `init` is given
`B` and `⌈(n + 1)^α⌉`. -/
def IntervalLIS : Prop :=
  ∃ init prog : Tree, ∀ (a : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℕ,
    ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a →
    let b := C * bits n B
    let N := ⌊(n : ℝ) ^ (1 + ε) * b⌋₊
    ∃ es, Play ((1000 + 2 * a) * bits n B) [] [] init prog (.pair (.num B) (.num ⌈((n : ℝ) + 1) ^ α⌉₊)) A policy N N s es ∧
      Each ⌊(n : ℝ) ^ (1 - α + ε) * b⌋₊ ⌊(n : ℝ) ^ (α + ε) * b⌋₊ es ∧ Correct answer A es

/-! **Second theorem:** the LIS of the whole array after every assignment. It is `CubeFinal.WholeLIS` in `CubeFinalStmt.lean`, which uses only definitions of this file. -/

/-! **Third theorem:** range LIS with both operations in `n^(4/9)` steps up to logarithms, with random bits. It is `BelowRoom.BelowHalfLIS` in `BelowRoomClaim.lean`, which uses only definitions of this file. -/

end RangeLIS.Final
