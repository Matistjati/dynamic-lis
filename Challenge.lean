module

public import Mathlib

/-!
# Challenge: longest increasing subsequences under assignments, on a word RAM

**This is the short statement of the upper bounds, and the best place to start.** An array of `n` entries changes by assignments. Wanted is the exact length of a longest strictly
increasing subsequence (LIS). Each theorem says that there are programs of a word RAM for this and bounds their instructions and their memory:

* `intervalLIS`: the LIS of every range, deterministic, for every trade-off between assignments and queries;
* `wholeLIS`: the LIS of the whole array after every assignment, `n^(1/3)` instructions up to logarithms, with random words.

**What is defined here, in this order:** the machine (`Instr`, `step`): 32 registers, one unit of time for each instruction, no result if a number is not a word or an address is outside of the
memory; the problem (`lis` by brute force, `Op`, `answer`), what it means that all answers are right (`Correct`) and what the bounds mean (`Each`, `bits`); input, operations and
answers of a program (`input`, `opRegs`, `Run`, `Play`); the statements. There is no cost model, and there is nothing about the algorithms.

**What to know.** The theorems are about growth and nothing else: constants and powers of logarithms are huge, and a word has `O(log (n + B))` bits, but with a factor of at least 1000. The comment of
each statement says what it does not say. `Ram.Second.explicit` has the constants that the proof of `wholeLIS` gives.

`Tree`, `cell` and `Op.tree` are not used by the statements. They are here because Lean compiles the `match` of `Op.tree` once and uses it again in `answer`.

This file is generated: it has the statements and copies of all definitions in them, and imports only Mathlib. `lake comparator` checks that `Solution.lean` proves the same.
-/

@[expose] public section

/-! ## From `RangeLIS/Machine/Ram.lean` -/
section
-- In the project this file imports little of Mathlib, and so `2 ^ w` is the power of Lean's core. This line has the same effect here.
attribute [local instance 2000] instPowNat

namespace RangeLIS.Ram
/-- The names of the registers. -/
abbrev Reg := Fin 32

inductive Instr where
  /-- `d := n` -/
  | const (d : Reg) (n : ℕ)
  /-- `d := a` -/
  | move (d a : Reg)
  /-- `d := a + b` -/
  | add (d a b : Reg)
  /-- `d := a - b` -/
  | sub (d a b : Reg)
  /-- `d := a * b` -/
  | mul (d a b : Reg)
  /-- `d := a / b`, rounded down -/
  | div (d a b : Reg)
  /-- `d := memory[a]` -/
  | load (d a : Reg)
  /-- `memory[a] := b` -/
  | store (a b : Reg)
  /-- go to instruction `l` -/
  | jump (l : ℕ)
  /-- go to instruction `l` if `a < b` -/
  | jlt (a b : Reg) (l : ℕ)
  /-- go to instruction `l` if `a = b` -/
  | jeq (a b : Reg) (l : ℕ)
  | halt
  deriving DecidableEq

abbrev Program := List Instr

/-- `w`: the number of bits of a word. `cells`: the number of memory cells. -/
structure Size where
  w : ℕ
  cells : ℕ

/-- `pc`: the number of the next instruction. -/
structure State where
  pc : ℕ
  reg : Reg → ℕ
  mem : ℕ → ℕ

/-- `f`, but `v` at `i`. -/
def set {α : Type} [DecidableEq α] (f : α → ℕ) (i : α) (v : ℕ) : α → ℕ := fun j => if j = i then v else f j

/-- The word `v` is put into register `d`, and the program goes on with the next instruction. -/
def State.put (s : State) (d : Reg) (v : ℕ) : State := ⟨s.pc + 1, set s.reg d v, s.mem⟩

/-- **One step.** A machine that has halted stays as it is. -/
def step (R : Size) (P : Program) (s : State) : Option State :=
  match P[s.pc]? with
  | none => none
  | some i => match i with
    | .const d n => if n < 2 ^ R.w then some (s.put d n) else none
    | .move d a => some (s.put d (s.reg a))
    | .add d a b => if s.reg a + s.reg b < 2 ^ R.w then some (s.put d (s.reg a + s.reg b)) else none
    | .sub d a b => if s.reg b ≤ s.reg a then some (s.put d (s.reg a - s.reg b)) else none
    | .mul d a b => if s.reg a * s.reg b < 2 ^ R.w then some (s.put d (s.reg a * s.reg b)) else none
    | .div d a b => if s.reg b ≠ 0 then some (s.put d (s.reg a / s.reg b)) else none
    | .load d a => if s.reg a < R.cells then some (s.put d (s.mem (s.reg a))) else none
    | .store a b => if s.reg a < R.cells then some ⟨s.pc + 1, s.reg, set s.mem (s.reg a) (s.reg b)⟩ else none
    | .jump l => some { s with pc := l }
    | .jlt a b l => some { s with pc := if s.reg a < s.reg b then l else s.pc + 1 }
    | .jeq a b l => some { s with pc := if s.reg a = s.reg b then l else s.pc + 1 }
    | .halt => some s

/-- `t` steps. -/
def steps (R : Size) (P : Program) : ℕ → State → Option State
  | 0, s => some s
  | t + 1, s => (step R P s).bind (steps R P t)

/-- Started in `s`, the program halts after at most `t` steps, in `s'`. -/
def Halts (R : Size) (P : Program) (t : ℕ) (s s' : State) : Prop := ∃ k ≤ t, steps R P k s = some s' ∧ P[s'.pc]? = some .halt

/-- All registers and all cells hold words. -/
def State.Words (R : Size) (s : State) : Prop := (∀ i, s.reg i < 2 ^ R.w) ∧ ∀ a, s.mem a < 2 ^ R.w
end RangeLIS.Ram
end

/-! ## From `RangeLIS/Machine/Statement.lean` -/
section
namespace RangeLIS.Final
/-- A program is a finite tree. -/
inductive Tree where
  | num (z : ℤ)
  | pair (a b : Tree)

/-- An empty cell is `0`, a cell with `v` is `(v, 0)`. -/
def cell : Option ℤ → Tree
  | none => .num 0
  | some v => .pair (.num v) (.num 0)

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

/-- The length of a longest strictly increasing subsequence; empty cells do not count. -/
noncomputable def lis (A : List (Option ℤ)) : ℕ :=
  sSup {k | ∃ l : List ℤ, l.Sublist (A.filterMap id) ∧ l.SortedLT ∧ l.length = k}

def update (A : List (Option ℤ)) : Op → List (Option ℤ)
  | .assign x v => A.set x v
  | .query _ _ => A

noncomputable def answer (A : List (Option ℤ)) : Op → ℕ
  | .assign _ _ => 0
  | .query l r => lis ((A.take (r + 1)).drop l)

/-- What happened at one operation. -/
structure Event where
  op : Op
  out : ℤ
  time : ℕ

/-- All answers are right. -/
def Correct (ans : List (Option ℤ) → Op → ℕ) : List (Option ℤ) → List Event → Prop
  | _, [] => True
  | A, e :: es => e.out = ans (update A e.op) e.op ∧ Correct ans (update A e.op) es

def Op.isAssign : Op → Bool
  | .assign _ _ => true
  | .query _ _ => false

/-- Every assignment takes at most `t` steps, every query at most `q`. -/
def Each (t q : ℕ) (es : List Event) : Prop := ∀ e ∈ es, e.time ≤ if e.op.isAssign then t else q

/-- The number of bits of `n + B + 1`. -/
def bits (n B : ℕ) : ℕ := Nat.log2 (n + B + 1) + 1
end RangeLIS.Final
end

/-! ## From `RangeLIS/Machine/RamIO.lean` -/
section
-- In the project this is a file of its own, and Lean compiles its `match` expressions there. With this option it does the same here, instead of using those from above again.
set_option bootstrap.genMatcherCode false

namespace RangeLIS.Ram
open RangeLIS.Final (Op Event)
def sign (z : ℤ) : ℕ := if z < 0 then 1 else 0

/-- Register `10`: the kind (`0`: empty an entry, `1`: assign a value, `2`: a query); `11`: the entry, or the left end; `12 13`: the value, or the right end. -/
def opRegs (q : Op) (r : Reg → ℕ) : Reg → ℕ := match q with
  | .assign x none => set (set r 10 0) 11 x
  | .assign x (some v) => set (set (set (set r 10 1) 11 x) 12 (sign v)) 13 v.natAbs
  | .query a c => set (set (set (set r 10 2) 11 a) 12 0) 13 c

/-- The next `s` operations, from the state `c`; `es`: what happens. -/
def Run (R : Size) (P : Program) (policy : List ℤ → Op) : ℕ → State → List ℤ → List Event → Prop
  | 0, _, _, es => es = []
  | s + 1, c, seen, es =>
    let c₀ : State := ⟨0, opRegs (policy seen) c.reg, c.mem⟩
    ∃ t c' z es', c₀.Words R ∧ Halts R P t c₀ c' ∧ c'.reg 12 = sign z ∧ c'.reg 13 = z.natAbs ∧ es = ⟨policy seen, z, t⟩ :: es' ∧ Run R P policy s c' (z :: seen) es'

/-- The two cells of an entry. -/
def entry : Option ℤ → List ℕ
  | none => [2, 0]
  | some v => [sign v, v.natAbs]

/-- The start: tape, array `A`, two parameters. -/
def input (L : ℕ) (tape : List ℕ) (A : List (Option ℤ)) (x y : ℕ) : State where
  pc := 0
  reg i := if i = 3 then tape.length else if i = 5 then A.length else if i = 8 then L else if i = 13 then x else if i = 15 then y else 0
  mem a := (tape ++ A.flatMap entry).getD a 0

/-- **A run from the start.** Preprocessing halts after at most `t₀` instructions. -/
def Play (R : Size) (P : Program) (L : ℕ) (tape : List ℕ) (A : List (Option ℤ)) (x y : ℕ) (policy : List ℤ → Op) (t₀ s : ℕ) (es : List Event) : Prop :=
  ∃ c, (input L tape A x y).Words R ∧ Halts R P t₀ (input L tape A x y) c ∧ Run R P policy s c [] es
end RangeLIS.Ram
end

/-! ## From `RangeLIS/Machine/RamStatement.lean` -/
section
namespace RangeLIS.Ram
open RangeLIS.Final (Op answer Correct Each bits)
/-- **First theorem on the RAM.** Range LIS, deterministic, for every `α` between `0` and `1`: an assignment takes `n^(1 - α + ε)` instructions and a query `n^(α + ε)`, preprocessing takes
`n^(1 + ε)` instructions, and the memory has so many cells, all times **one** factor `C · bits`, for at most `n ^ a` operations on words of `w = (1000 + 2 a) · bits` bits. `bits` is about
`log₂ (n + B)`. **There is one program for all `a`, `ε`, `α`, `n` and `B`**; `C` depends only on `a` and `ε`. The program gets the empty tape, the array, `B`, `⌈(n + 1)^α⌉` and the number `w`
of bits; it does not get `ε`, and `w` does not depend on `ε`. -/
def IntervalLIS : Prop :=
  ∃ P : Program, ∀ (a : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℕ,
    ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a →
    let w := (1000 + 2 * a) * bits n B
    let b := C * bits n B
    let N := ⌊(n : ℝ) ^ (1 + ε) * b⌋₊
    ∃ es, Play ⟨w, N⟩ P w [] A B ⌈((n : ℝ) + 1) ^ α⌉₊ policy N s es ∧
      Each ⌊(n : ℝ) ^ (1 - α + ε) * b⌋₊ ⌊(n : ℝ) ^ (α + ε) * b⌋₊ es ∧ Correct answer A es
end RangeLIS.Ram
end

/-! ## From `RangeLIS/Machine/RamMain.lean` -/
section
namespace RangeLIS.Ram.First
open RangeLIS.Final (Tree Op Event answer Correct Each bits)
/-- **The first theorem on the word RAM**, without hypotheses. -/
theorem _root_.RangeLIS.Ram.intervalLIS : IntervalLIS := by
  sorry
end RangeLIS.Ram.First
end

/-! ## From `RangeLIS/Machine/RamStatementWhole.lean` -/
section
namespace RangeLIS.Ram
open RangeLIS.Final (Op Correct Each bits)
/-- **Second theorem on the RAM.** The LIS of the whole array after every assignment: each operation is an assignment (`isAssign`), and the number that comes back with it is the length after it. The memory
starts with `r` random words of `w` bits, which do not depend on the array and the policy. With probability at least `1 - n^(-e)` everything is right **and** every assignment takes `n^(1/3)` instructions, after
preprocessing in `n` instructions and with `n` cells of memory, all times **one** factor `C · d ^ 3 · bits ^ 47`, for at most `n ^ a` assignments. Here `d = 2 a + e + 8`, `bits` is about `log₂ (n + B)`,
`w = (1000 + d) · bits` and `r = 64 d · bits`, so there are `64 d (1000 + d) · bits ^ 2` random bits.
**There is one program and one `C` for all `a`, `e`, `n` and `B`.** The program gets the random words, the array, `r`, `n`, `B`, `d` and the number `w` of bits. So this is
**Monte Carlo, also for time and memory**: on the other random words nothing is said, also not that the program halts. Entries may be empty at the start, but no assignment empties one. (`n = 1` is left out because the claim would be empty: the probability
would be at least `0`. For the same reason nothing is claimed for `e = 0`, not even that an answer is right.)

What it does not say:
* **It is about growth only.** Because of `bits ^ 47`, the bound `n^(1/3) b` is above `n` for all `n` up to about `2 ^ 676`, even with `C = 1`, and with the proved `C = 2 ^ 1000` up to about `n = 2 ^ 2300`.
* The policy sees the answers, not the random words, the memory or the times. On good random words the answers are the true lengths, so it can do no more than a fixed sequence of assignments.

The proof gives `C = 2 ^ 1000`, whatever `a`, `e`, `n` and `B` are (`Second.explicit` in `RamMainWhole.lean`). With this `C` all `n b` cells have addresses of `w` bits. -/
def WholeLIS : Prop :=
  ∃ (P : Program) (C : ℕ), ∀ (a e n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    A.length = n → 2 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ (policy seen).isAssign ∧ ∀ x, policy seen ≠ .assign x none) → s ≤ n ^ a →
    let d := 2 * a + e + 8
    let w := (1000 + d) * bits n B
    let r := 64 * d * bits n B
    let b := C * d ^ 3 * bits n B ^ 47
    let t := ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊
    (1 - 1 / (n : ℝ) ^ e) * (2 ^ w) ^ r ≤ Nat.card {ω : Fin r → Fin (2 ^ w) //
      let tape := (List.ofFn ω).map (·.val)
      ∃ es, Play ⟨w, n * b⟩ P w tape A B d policy (n * b) s es ∧ Each t t es ∧ Correct (fun A _ => Final.lis A) A es}
end RangeLIS.Ram
end

/-! ## From `RangeLIS/Machine/RamMainWhole.lean` -/
section
namespace RangeLIS.Ram.Second
open RangeLIS.Final (Tree Op Event Correct Each bits)
/-- **The second theorem on the word RAM**, without hypotheses. -/
theorem _root_.RangeLIS.Ram.wholeLIS : WholeLIS := by
  sorry
end RangeLIS.Ram.Second
end
