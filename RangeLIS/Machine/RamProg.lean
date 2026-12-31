import RangeLIS.Machine.RamCode
import RangeLIS.Machine.HeapInv

/-!
# Words of the heap machine in registers, and the arithmetic of the RAM program

A word of the heap machine is stored in **two** words of the RAM: a tag (`0`: a number that is not negative, `1`: a negative number, `2`: an address) and the size of the
number or the address of the first cell of the pair. So a number with `|z| < 2 ^ L` needs RAM words of `L` bits, no more.

`prim2C` is the part of the program for the primitive operations of the heap machine that take a pair. The two words of the pair are in the registers `14 15` and `16 17`, the number of the
operation in `13`, and the result comes to `2 3`. The registers `22` and `23` are for addresses and constants.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

/-- The pair at the address in `a` is read into `d₀ … d₃`. -/
def get (a d₀ d₁ d₂ d₃ : Reg) : Cmd :=
  .op (.const 23 1) ;; .op (.move 22 a) ;; .op (.load d₀ 22) ;; .op (.add 22 22 23) ;; .op (.load d₁ 22) ;; .op (.add 22 22 23) ;; .op (.load d₂ 22) ;;
  .op (.add 22 22 23) ;; .op (.load d₃ 22)

/-- `(d₀, d₁) := (a₀, a₁)` -/
def mv (d₀ d₁ a₀ a₁ : Reg) : Cmd := .op (.move d₀ a₀) ;; .op (.move d₁ a₁)

/-- If `a` holds the number `n`, then `c`, else `d`. -/
def isC (a : Reg) (n : ℕ) (c d : Cmd) : Cmd := .op (.const 23 n) ;; .ifEq a 23 c d

/-- The result is the number `n`. -/
def out (n : ℕ) : Cmd := .op (.const 2 0) ;; .op (.const 3 n)

/-- Zero has no sign. -/
def norm : Cmd := isC 3 0 (.op (.const 2 0)) .skip

/-- `14 15` plus `16 17`. -/
def addC : Cmd :=
  .ifEq 14 16 (.op (.add 3 15 17) ;; .op (.move 2 14)) (.ifLt 15 17 (.op (.sub 3 17 15) ;; .op (.move 2 16)) (.op (.sub 3 15 17) ;; .op (.move 2 14))) ;; norm

def subC : Cmd := .op (.const 23 1) ;; .op (.sub 16 23 16) ;; addC

def mulC : Cmd := .op (.mul 3 15 17) ;; .ifEq 14 16 (.op (.const 2 0)) (.op (.const 2 1)) ;; norm

def divC : Cmd :=
  isC 17 0 (out 0) <| isC 14 0 (.op (.div 3 15 17) ;; .op (.move 2 16) ;; norm) <|
    .op (.const 23 1) ;; .op (.sub 3 15 23) ;; .op (.div 3 3 17) ;; .op (.add 3 3 23) ;; .op (.sub 2 23 16)

def ltC : Cmd :=
  .ifEq 14 16 (isC 14 0 (.ifLt 15 17 (out 1) (out 0)) (.ifLt 17 15 (out 1) (out 0))) (isC 14 0 (out 0) (out 1))

def eqC : Cmd := .ifEq 14 16 (.ifEq 15 17 (out 1) (out 0)) (out 0)

/-- Instruction number `13` on the pair `14 – 17`. -/
def prim2C : Cmd :=
  isC 13 1 (mv 2 3 14 15) <|
  isC 13 2 (mv 2 3 16 17) <|
  isC 13 3 addC <|
  isC 13 4 subC <|
  isC 13 5 mulC <|
  isC 13 6 divC <|
  isC 13 7 ltC eqC

/-! ### How a word is stored -/

open RangeLIS.Final (Word)

def tag : Word → ℕ
  | .num z => if z < 0 then 1 else 0
  | .ptr _ => 2

/-- The size of the number, or the cell `f a` of the pair `a`. -/
def payOf (f : ℕ → ℕ) : Word → ℕ
  | .num z => z.natAbs
  | .ptr a => f a

end RangeLIS.Ram
