module

public import Mathlib

/-!
# Challenge: ranges with both operations below `√n`, on a word RAM

**Read `Challenge.lean` first.** This is one more theorem about the same problem and the same word RAM. The definitions are copies of those in `Challenge.lean`; new are only
`Amortised` and the statement at the end. (It is a file of its own because the comparator would refuse both statements in one, for the name of a small proof about the number 2.)

* `belowHalfLIS`: the LIS of every range, both operations in `n^(4/9)` instructions up to logarithms, with random bits (assignments amortised).

**What is defined here, in this order:** the machine (`Instr`, `step`): 32 registers, one unit of time for each instruction, no result if a number is not a word or an address is outside of the
memory; the problem (`lis` by brute force, `Op`, `answer`), what it means that all answers are right (`Correct`) and what the bounds mean (`Amortised`, `bits`); input, operations and
answers of a program (`input`, `opRegs`, `Run`, `Play`); the statement. There is no cost model, and there is nothing about the algorithms.

**What to know.** The theorem is about growth and nothing else: constants and powers of logarithms are huge, and a word has `O(log (n + B))` bits, but with a factor of at least 12,200. The comment of
the statement says what it does not say. `Ram.Third.numbers` has the constants that the proof of `belowHalfLIS` gives.

`Tree`, `cell` and `Op.tree` are not used by the statement. They are here because Lean compiles the `match` of `Op.tree` once and uses it again in `answer`.

This file is generated: it has the statement and copies of all definitions in it, and imports only Mathlib. `lake comparator --config=comparator-below.json` checks that `SolutionBelow.lean` proves the same.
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

/-- Every query takes at most `t` steps, and in **every prefix** the assignments take together at most `t` times their number. -/
def Amortised (t : ℕ) (es : List Event) : Prop :=
  (∀ e ∈ es, e.op.isAssign = false → e.time ≤ t) ∧
  ∀ k, let us := (es.take k).filter (·.op.isAssign); (us.map Event.time).sum ≤ us.length * t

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

/-! ## From `RangeLIS/Machine/RamStatementBelow.lean` -/
section
namespace RangeLIS.Ram
open RangeLIS.Final (Op Correct Amortised bits)
/-- **Third theorem on the RAM.** Range LIS with both operations in `n^(4/9)` instructions up to logarithms, for arrays without empty entries. The memory starts with `r = 512 (2 a + c + 12) · bits ^ 2` fair bits. The factor
is `b = C · bits ^ k`; words have `w = W · bits` bits; `bits` is about `log₂ (n + B)`.
**On every string of random bits**, for any number of operations, also after wrong answers: the memory has `n b` cells, whatever the number of operations is, and the program never uses another address; preprocessing takes at
most `n b` instructions; every single query takes at most `n^(4/9) b` instructions, and in every prefix of the run the assignments take together at most so many times their number. **For each fixed array and policy**, with
probability at least `1 - (64 (n + 2))^(-(c + 1))` all answers to the first `n ^ a` operations are right, in a run with these times.

The machine is deterministic: with the same random bits, array and policy all runs have the same operations and answers, also for different `s` (`Play.same_take` in `RamSame.lean`). The time in an event is an upper bound of the
number of instructions (`Halts`).

The program and `W`, `C`, `k` depend only on `a` and `c`. They are chosen one after the other: the program and `k` do not depend on the word size; `W` can be any number that is large enough for them; `C` is then a constant
times `W` (`Third.explicit` in `RamMainBelow.lean`).
**With numbers** (`Third.numbers` in `RamBelowNumbers.lean`): `k = 214`; every `W ≥ 12200 + 32 (a + c)`; `C = 2 ^ (4112 + 5 (a + c)) · W`. So a word has at least 12200 times as many bits as the numbers of the input: more than any computer
has in one word, but `O(log (n + B))`. All `n b` cells have addresses of `w` bits. The program gets the random bits, the array, `B` and the number `w`.

What it does not say:
* **It is about growth only.** `n^(4/9) b < n` means `n > b^(9/5)`. For the `k = 214` of the proof and `B = n` this would be so only from about `n = 2^4699` on if `C` were 1, and with the `C` of the proof (`a = c = 0`) from about
  `n = 2^12677` on. Nobody has tried to make the numbers small.
* The policy chooses each operation from the answers so far, and sees nothing else: no times, no memory, not the random bits. These stay in the memory; that the program reads them only in preprocessing is not said here. -/
def BelowHalfLIS : Prop :=
  ∀ a c : ℕ, ∃ (P : Program) (W C k : ℕ), ∀ (n B : ℕ) (A : List ℤ) (policy : List ℤ → Op), A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ ∀ x, policy seen ≠ .assign x none) →
    let w := W * bits n B
    let b := C * bits n B ^ k
    let r := 512 * (2 * a + c + 12) * bits n B ^ 2
    let play := fun (ω : Fin r → Bool) => Play ⟨w, n * b⟩ P w ((List.ofFn ω).map Bool.toNat) (A.map some) B 0 policy (n * b)
    (∀ ω s, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es) ∧
    (1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1)) * 2 ^ r ≤ Nat.card {ω : Fin r → Bool // ∀ s ≤ n ^ a, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es ∧ Correct Final.answer (A.map some) es}
end RangeLIS.Ram
end

/-! ## From `RangeLIS/Machine/RamBelowJoin.lean` -/
section
namespace RangeLIS.Ram
/-- **The third theorem on the word RAM**, without hypotheses. -/
theorem belowHalfLIS : BelowHalfLIS := by
  sorry
end RangeLIS.Ram
end
