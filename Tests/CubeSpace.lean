module

public import RangeLIS.CubeSpace.Memory
public meta import RangeLIS.CubeSpace.Memory

/-!
# The wrapper `spaceOps` (building again in the background, `RangeLIS/CubeSpace/Defs.lean`), against brute force

Run: `lake build Tests.CubeSpace`, some seconds. The structure `O` of the test keeps an array, computes every answer by brute force, and charges as much
as its contract allows (`dear`) or a varying part of it. It also counts the assignments it has seen since it was started.

After **every assignment** are compared with the true array: the answer, the array of the `O` that answers, its age (less than `4M`), the steps with
the bound that is proved (`rateE`, and `lateE` for number `M` of a period), and the next `O`: from the middle of the period on it must be finished,
with the array for which it was ordered, and it must be right for the array after the assignments that it has replayed.

**The budget.** `p` is the price of `O`, `q` the one that the program gets. With `q = p` (`part = 1`) no job may be late. With `q = p / part` jobs are late,
and everything must be as right as before.

**The memory.** The `O` of the test makes as many cells as it takes steps, the most that is allowed, and keeps them all. Compared are the cells that
are stored (what answers, the next `O`, or what its job has made so far with the two lists that it reads, the log) with preprocessing and the first
two numbers of the ledger, the same with the structure that was replaced last and all three numbers, and the ledger with its bound. And what `Recent`
in `Memory.lean` says is evaluated: every field of the state is computed again from the array of the date before the last and the assignments since.

Printed: assignments, take-overs, jobs that had steps left one assignment before the last, greatest age, assignments outside the array, late jobs |
wrong answers, wrong arrays in use, too old, over the bound, wrong next `O`, cells that the ledger does not have, ledger over its bound, states that
are not as `Recent` says, and the same if the contents of `ring` are left out. `kind = 0`
runs the program itself, `kind > 0` a copy of it with a planted error; the copy without an error (`kind = 9`) must agree with the program, in values
and steps.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Space.Smoke

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.Corridor (Later)

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def rnd (s k : ℕ) : ℕ := (s / 65536) % k
def flis (l : List ℤ) : ℕ := (l.foldl (fun (t : List ℤ) y => (t.takeWhile (· < y)) ++ y :: (t.dropWhile (· < y)).drop 1) []).length

structure Stub where
  a : Arr
  seen : ℕ
  cells : ℕ
  deriving DecidableEq

/-- `p` is the price, `S` the bound for an assignment. -/
def stub (M p S : ℕ) (dear : Bool) : ChainOps Stub M 0 :=
  let pay := fun (m h : ℕ) => if dear then m else rnd (next (next (h * 7919 + m))) (m + 1)
  { start := fun _ _ a => let x := pay (p * 2 * (a.length + M)) (vals a).length; ⟨⟨a, 0, x⟩, x⟩
    step := fun _ g o => let a := g.a.set o.1 (some o.2); let x := pay S (g.seen + o.1); ⟨(⟨a, g.seen + 1, g.cells + x⟩, flis (vals a)), x⟩ }

/-! ### A copy of the program with planted errors

1: one assignment is replayed at a time. 2: the next job does not get the present assignment. 3: two replayed assignments in the wrong order. 4: a
late job goes on, and nothing is built at once. 5: a job writes the log in the wrong order. 6: the next `O` takes over one assignment early. 7: a job
starts from its array without the log. 8: the log is not emptied. 9: no error. 10: what is built at once is built without the log. 11: a period ends, but
nobody takes over. 12: what is replaced is not thrown away (`keep` puts it into the new one). 13: the array of what is replaced is packed into one
number, which stands in the last cell of `ring`, from where it is packed again the next time (`hide`). With 11, 12 and 13 all answers are right and
the ledger is as small as without them. -/

variable {γ : Type} {M R : ℕ}

def writesM : List Op → Array (Option ℤ) → Run (Array (Option ℤ))
  | [], A => do tick; return A
  | (x, v) :: log, A => do tick; writesM log (← writeA A x (some v))

def renewM (kind : ℕ) (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a : Arr) (log : List Op) : Run (γ × Arr) := do
  tick
  let A ← toArrayL a
  let A ← if kind = 5 then writesM log A else writesS log A
  let b ← Renew.cells A 0 A.size
  let g ← O.start B ω (if kind = 7 then a else b)
  return (g, b)

def nextM (kind : ℕ) (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B budget age : ℕ) (ring : Array Op) :
    Next γ → Run (Next γ)
  | .making job a log => do
    let job ← job.work budget
    if age + 1 = M then
      match job.take? with
      | some (g, b) => return .running g b
      | none =>
        if kind = 4 then return .making job a log
        let r ← renewS O ω B a (if kind = 10 then [] else log)
        return .running r.1 r.2
    else return .making job a log
  | .running g a => do
    let i := if kind = 1 then age - M else 2 * (age - M)
    let r₁ ← O.step ω g (ring.getD (if kind = 3 then i + 1 else i) (0, 0))
    if kind = 1 then return .running r₁.1 a
    let r₂ ← O.step ω r₁.1 (ring.getD (if kind = 3 then i else i + 1) (0, 0))
    return .running r₂.1 a

def stepM (kind : ℕ) (keep : γ → γ → γ) (hide : Op → γ → Op) (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (W : State γ) (op : Op) : Run (State γ × ℕ) := do
  tick
  let r ← O.step ω W.serve op
  let ring ← writeA W.ring W.age op
  let next ← nextM kind O ω W.B W.budget W.age ring W.next
  if W.age + 1 = (if kind = 6 then 2 * M - 1 else 2 * M) then
    match next with
    | .running g a =>
      let log := if kind = 2 then W.log else op :: W.log
      let g := if kind = 11 then r.1 else if kind = 12 then keep r.1 g else g
      let ring := if kind = 13 then ring.setIfInBounds (2 * M - 1) (hide (W.ring.getD (2 * M - 1) (0, 0)) r.1) else ring
      return (⟨W.B, W.budget, g, .making (.defer (renewM kind O ω W.B a log)) a log, if kind = 8 then log else [], ring, 0⟩, r.2)
    | .making job a log => return (⟨W.B, W.budget, r.1, .making job a log, op :: W.log, ring, W.age + 1⟩, r.2)
  else return (⟨W.B, W.budget, r.1, next, op :: W.log, ring, W.age + 1⟩, r.2)

/-! ### The comparison -/

/-- For `keep` and `hide`. -/
def keepS (old g : Stub) : Stub := { g with cells := g.cells + old.cells }
def hideS (cell : Op) (old : Stub) : Op := (old.a.foldl (fun h x => h * 64 + (match x with | none => 1 | some v => (v + 30).toNat)) cell.1, 0)

def test (runs steps kind part : ℕ) (dear : Bool) : String × Array ℕ := Id.run do
  let mut s := 4711; let mut c := Array.replicate 15 0
  for _ in [0:runs] do
    s := next s; let T := 5 + rnd s 3
    s := next s; let M := T + rnd s 8
    s := next s; let N := rnd s (4 * M)
    s := next s; let B := 1 + rnd s 9
    s := next s; let p := 1 + rnd s 60
    let S := stepE ⟨p, 0⟩ T N M B 0 1
    let q := p / part
    let rate := rateE ⟨p, 0⟩ ⟨q, 0⟩ T N M B 0 1; let late := lateE ⟨p, 0⟩ ⟨q, 0⟩ N M B 0 1; let whole' := jobE ⟨p, 0⟩ N M B 0 1
    let mut a : Arr := []
    for _ in [0:N] do
      s := next s
      a := (if rnd s 5 = 0 then none else some ((rnd (next s) (2 * B + 1) : ℕ) - (B : ℤ))) :: a
    let O : ChainOps Stub M 0 := stub M p S dear
    let ω : Tape (Shared.Scale M) 0 := fun _ _ => 0
    let first := startS O ⟨q, 0⟩ 1 B ω a
    let mut W := first.val
    let left := fun (W : State Stub) => match W.next with | .making job _ _ => job.unpaid | _ => 0
    let mut m : Ledger := ⟨0, 0, 0⟩; let mut whole := left W; let mut dropped := 0; let mut fresh := true
    -- the arrays after every assignment so far, the last one first; the array for which the next `O` was ordered
    let mut past : List Arr := [a]; let mut base := a
    -- for `Recent`: the last two dates at which a period ended, the array then, and the assignments since; the steps of each of them
    let mut date := (a, ([] : List Op), ([] : List ℕ)); let mut order := date
    for _ in [0:steps] do
      s := next s; let x := rnd s (N + 2)
      s := next s; let y : ℤ := (rnd s (2 * B + 1) : ℕ) - (B : ℤ)
      a := a.set x (some y); past := a :: past
      let r := if kind = 0 then stepS O ω W (x, y) else stepM kind keepS hideS O ω W (x, y)
      if kind = 9 then
        let q := stepS O ω W (x, y)
        if q.val.2 ≠ r.val.2 || q.cost ≠ r.cost || q.val.1.serve.a ≠ r.val.1.serve.a then c := c.modify 5 (· + 1)
      match W.next with
      | .making job _ _ =>
        if W.age + 1 = M && job.take?.isNone then c := c.modify 2 (· + 1)
        if W.age + 1 = M && W.budget < job.unpaid then c := c.modify 12 (· + 1)
      | _ => pure ()
      let gone := W.serve.cells; let most := rate + if W.age + 1 = M then late else 0
      W := r.val.1
      m := m.add r.cost W
      date := (date.1, (x, y) :: date.2.1, r.cost :: date.2.2); order := (order.1, (x, y) :: order.2.1, r.cost :: order.2.2)
      if W.age = 0 then date := order; order := (a, [], [])
      if W.age = 0 then whole := left W; dropped := gone; fresh := false
      let old := date.2.1.drop order.2.1.length
      let stored := decide (W.serve = after O ω (O.start B ω date.1).val date.2.1.reverse ∧ W.B = B ∧ W.budget = first.val.budget ∧ W.log = order.2.1 ∧
        W.ring.size = 2 * M ∧ W.age = order.2.1.length ∧ date.2.1.length < 4 * M ∧ date.2.2.sum ≤ m.total) && match W.next with
        | .making job b log => decide (b = date.1 ∧ log = old ∧ job.result = (renewS O ω B b log).val)
        | .running g b => decide (b = order.1 ∧ g = after O ω (O.start B ω b).val (order.2.1.reverse.take g.seen))
      -- every cell of `ring` is as at first, or one of these assignments
      let young := W.ring.toList.all fun o => o = (0, 0) || date.2.1.contains o
      if !stored then c := c.modify 14 (· + 1)
      if !(stored && young) then c := c.modify 13 (· + 1)
      let live := W.serve.cells + W.log.length + match W.next with
        | .making job _ _ => whole - job.unpaid + if fresh then 0 else 2 * M + N
        | .running g b => g.cells + b.length
      if first.cost + m.now + m.last < live || first.cost + m.total < live + dropped then c := c.modify 10 (· + 1)
      if 6 * M * rate + 3 * whole' < m.total then c := c.modify 11 (· + 1)
      c := c.modify 0 (· + 1)
      if N ≤ x then c := c.modify 4 (· + 1)
      if W.age = 0 then c := c.modify 1 (· + 1); base := a
      c := c.modify 3 (max W.serve.seen)
      if r.val.2 ≠ flis (vals a) then c := c.modify 5 (· + 1)
      if W.serve.a ≠ a then c := c.modify 6 (· + 1)
      if 4 * M ≤ W.serve.seen then c := c.modify 7 (· + 1)
      if most < r.cost then c := c.modify 8 (· + 1)
      match W.next with
      | .making _ _ _ => if M ≤ W.age then c := c.modify 9 (· + 1)
      | .running g b => if b ≠ base || g.seen ≠ 2 * (W.age - M) || past.getD (W.age - g.seen) [] ≠ g.a then c := c.modify 9 (· + 1)
  return (s!"error {kind}, budget 1/{part}, dear {dear}: assignments, taken over, busy to the end, greatest age, outside, late | answers, arrays, " ++
    s!"too old, over, next, cells, ledger, not recent, the same without the contents of ring = {c.toList.take 5 ++ [c.getD 12 0]} | {(c.toList.drop 5).take 7 ++ [c.getD 13 0, c.getD 14 0]}", c)

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  for (runs, steps, kind, part, dear) in [(60, 150, 0, 1, true), (60, 150, 0, 1, false), (6, 800, 0, 1, true), (60, 150, 0, 3, true), (60, 150, 0, 100, true),
      (30, 150, 0, 100, false), (20, 150, 9, 1, true), (20, 150, 9, 100, false)] do
    let c := test runs steps kind part dear
    let n := fun i => c.2.getD i 0
    say c.1 (n 5 + n 6 + n 7 + n 8 + n 9 + n 10 + n 11 + n 13 == 0 && n 0 > 1000 && n 1 > 50 && n 3 > 20 && n 4 > 100 &&
      (if part = 1 then n 12 == 0 && (!dear || n 2 > 50) else n 12 > 50))
  for (kind, part) in [(1, 1), (2, 1), (3, 1), (4, 3), (5, 1), (6, 1), (7, 1), (8, 1), (10, 3), (11, 1), (12, 1), (13, 1)] do
    let c := test 10 300 kind part true
    let n := fun i => c.2.getD i 0
    say s!"planted, {c.1}" ((if 12 ≤ kind then n 5 + n 6 + n 7 + n 8 + n 9 + n 11 == 0 else n 5 + n 6 + n 7 + n 8 + n 9 > 0) && n 13 > 0 &&
      (kind ≠ 13 || n 10 + n 14 == 0) && (kind ≠ 11 || n 5 + n 6 + n 8 + n 11 == 0) && (kind ≠ 4 || (n 5 + n 6 == 0 && n 7 > 0 && n 11 > 0)) && (kind ≠ 10 || n 5 > 0))
  IO.println "CUBE SPACE OK"

end DynLIS.CubeOuter.Space.Smoke
