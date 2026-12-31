import Mathlib.Data.Fin.Basic

/-!
# A standard word RAM

A memory of `cells` cells and 32 registers; each holds a word, that is a natural number less than `2 ^ w`. A program is a finite list of instructions; each takes one
unit of time. Division rounds down; no other instruction rounds or cuts off: when a result is not a word, when a difference would be negative, when a divisor is zero or an address is not below `cells`, it
stops with no result (`none`). So nothing here depends on what a real machine does in these cases.

Nothing in this file is about LIS or about any other machine.
-/

set_option autoImplicit false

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
