import RangeLIS.Machine.RamMain
import RangeLIS.Machine.RamMainWhole
import RangeLIS.Machine.RamProgBelow

/-!
Writes the RAM programs `First.program` and `Second.program` to `ram_program.txt` and `ram_program_whole.txt`, one instruction in each line, into the folder in the environment variable `RAM_OUT` (without it: `.lake`);
`scripts/ram_sim.cpp` runs them. Nothing depends on this file.

`Second.program` cannot be run to the end: for `n = 2` its preprocessing takes more than `10 ^ 15` steps of the machine with pairs. So a third file, `ram_program_small.txt`, is made by the same functions from
`Second.tab` with six smaller numbers (`small`). It is **not** `Second.program`, and no theorem is about it. Five of the numbers are budgets for the jobs or constants in them, the sixth is the number `32` in the number of
repetitions.

`Third.program a c` is written for `a = c = 1`, to `ram_program_below.txt`: the four marks in `Third.tab` are replaced by `limK 1 1`, `211`, `1`, `1`.

The table is read back from the constant `First.tab` or `Second.tab`, the term that the kernel has checked. Then the Lean functions of `RcMain.lean` make the program from it, those that define the two programs. They are run by the Lean interpreter here. `scripts/run_ram.sh` checks the result: the length and a fingerprint of the
first two files are the numbers that `Checks/ProgramSize.lean` and `Checks/ProgramPrint.lean` prove for the two programs.
-/

set_option autoImplicit false

open Lean Meta Elab Command RangeLIS.Ram
open RangeLIS.Final (Word)

namespace RamExport

def natE : Expr → MetaM Nat
  | .lit (.natVal n) => return n
  | e => throwError "not a literal: {e}"

def intE : Expr → MetaM Int
  | .app (.const ``Int.ofNat _) n => return (← natE n : Nat)
  | .app (.const ``Int.negSucc _) n => return Int.negSucc (← natE n)
  | e => throwError "not an integer: {e}"

def wordE : Expr → MetaM Word
  | .app (.const ``Word.num _) z => return .num (← intE z)
  | .app (.const ``Word.ptr _) k => return .ptr (← natE k)
  | e => throwError "not a word: {e}"

partial def tabE (e : Expr) (a : Array (Word × Word)) : MetaM (Array (Word × Word)) := do
  match e.getAppFnArgs with
  | (``Rc.Tab.leaf, #[u, v, _]) => return a.push (← wordE u, ← wordE v)
  | (``Rc.Tab.node, #[_, l, r]) => tabE r (← tabE l a)
  | _ => throwError "not a table: {e}"

def line : Instr → String
  | .const d n => s!"c {d} {n}"
  | .move d a => s!"m {d} {a}"
  | .add d a b => s!"+ {d} {a} {b}"
  | .sub d a b => s!"- {d} {a} {b}"
  | .mul d a b => s!"* {d} {a} {b}"
  | .div d a b => s!"/ {d} {a} {b}"
  | .load d a => s!"l {d} {a}"
  | .store a b => s!"s {a} {b}"
  | .jump l => s!"j {l}"
  | .jlt a b l => s!"< {a} {b} {l}"
  | .jeq a b l => s!"= {a} {b} {l}"
  | .halt => "h"

def value (n : Name) : MetaM Expr := do
  let some e := (← getConstInfo n).value? | throwError "no value: {n}"
  return e

/-- Smaller numbers for tests of the second program: `(old, new)`. -/
def small : List (Int × Int) :=
  [(1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688, 1), (4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794752, 1),
    (44, 0), (10 ^ 40, 1), (10 ^ 60, 1), (32, 1)]

def change (l : List (Int × Int)) : Word → Word
  | .num z => .num ((l.lookup z).getD z)
  | w => w

def run (tab initAt progAt : Name) (file : System.FilePath) (l : List (Int × Int) := []) (two : Bool := true) : MetaM Unit := do
  let t₀ ← tabE (← value tab) #[]
  for (z, _) in l do unless t₀.any fun (u, v) => u == .num z || v == .num z do throwError "{z} is not in the table"
  let t := t₀.map fun (u, v) => (change l u, change l v)
  let i ← natE (← value initAt)
  let j ← natE (← value progAt)
  let p := Rc.ram t (.ptr i) (.ptr j) two
  let h ← IO.FS.Handle.mk (((← IO.getEnv "RAM_OUT").getD ".lake" : System.FilePath) / file) .write
  for x in p do h.putStrLn (line x)
  logInfo m!"{t.size} pairs, {p.length} instructions"

/-- The numbers for the marks, for `a = c = 1`. -/
def numbers : MetaM (List (Int × Int)) := do
  let K ← natE (← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkApp2 (mkConst ``RangeLIS.Machine.BelowConst.limK) (mkRawNatLit 1) (mkRawNatLit 1))))
  return [(10 ^ 9 + 1, K), (10 ^ 9 + 2, 211), (10 ^ 9 + 3, 1), (10 ^ 9 + 4, 1)]

end RamExport

run_meta RamExport.run ``First.tab ``First.initAt ``First.progAt "ram_program.txt"
run_meta RamExport.run ``Second.tab ``Second.initAt ``Second.progAt "ram_program_whole.txt"
run_meta RamExport.run ``Second.tab ``Second.initAt ``Second.progAt "ram_program_small.txt" RamExport.small
run_meta do RamExport.run ``Third.tab ``Third.initAt ``Third.progAt "ram_program_below.txt" (← RamExport.numbers) false
run_meta do RamExport.run ``Third.tab ``Third.initAt ``Third.progAt "ram_program_marks.txt" [] false
