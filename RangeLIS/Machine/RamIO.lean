import RangeLIS.Machine.Ram
import RangeLIS.Machine.Statement

/-!
# A data structure on the word RAM: input, operations, answers

With `Ram.lean` this is all that a reader needs of the RAM. **There is no heap here, no pairs, no counters**: only cells and registers.

* The input: the memory holds the tape, then the array, two cells for each entry (sign and size of the value; `2 0` for an empty entry), and zeros. The registers hold the
  position and the length of the array, two parameters, the number `L`, and zeros (`input`). `L` is a number of bits that the program may use for its own numbers; the RAM may have longer words.
* An operation is written into the registers `10` to `13` (`opRegs`), and the program starts at instruction `0`. When it halts, the answer is in the registers `12` (sign) and `13` (size).
  The registers and the memory stay as they are for the next operation, which may depend on all answers so far.
* The memory has `R.cells` cells; at any other address the machine stops without a result. So a run in a small `R` is a statement about space.
-/

set_option autoImplicit false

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
