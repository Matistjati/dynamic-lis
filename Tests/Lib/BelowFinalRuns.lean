module

public import RangeLIS.BelowHalf.Final
public meta import RangeLIS.BelowHalf.Final

/-!
# The program of `RangeLIS.Headline.BelowHalf` itself, on small arrays (used by `Tests/BelowFinal.lean`, `Tests/BelowFinalLong.lean`)

`rangeLisS` itself is run against `rangeLis` (brute force) on random small arrays and requests. For such `n` every term of the outer partition is a leaf, since its cutoff is `T ^ 2` with
`T ≥ 16`: so this runs the file, the frame, the guard, one epoch, the leaves, the small piece and the imported indices, **not** the low and high terms and no second epoch. For those see `Tests/BelowFrame.lean`,
`BelowRoute`, `BelowReplay`, `BelowHigh`. Control: with the limit `K = 0` the guard gives up and the answers must be wrong.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame.Tests

open Odds (numBits)

def rnd (k : ℕ) : ℕ := let x := (k * 2654435761 + 12345) % 4294967296; let x := (x ^^^ (x >>> 15)) * 2246822519 % 4294967296; (x ^^^ (x >>> 13)) % 65536

def tape (n s : ℕ) : List Bool := (List.range (numBits 1 1 n)).map fun i => decide (rnd (i + 100000 * s) % 2 = 1)

/-- Requests that do not look at the replies. -/
def policy (n s len : ℕ) : Policy := fun seen =>
  let k := seen.length
  let r := fun j => rnd (7 * k + j + 1000 * s + 17)
  if len ≤ k then none else if k % 2 = 0 then some (.assign (r 1 % n) (r 2 % 5)) else some (.ask (r 3 % (n + 1)) (r 4 % n))

/-- Requests, queries, answers of 2 or more, wrong answers, most steps of a query. -/
def try_ (K n s len : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let A := (List.range n).map fun i => ((rnd (i + 31 * s) % 5 : ℕ) : ℤ)
  let L := (rangeLisS K 3 1 1).play (tape n s) A (policy n s len) len
  let I := ideal (policy n s len) len A []
  let asks := L.filter (·.req.isAsk)
  (L.length, asks.length, (asks.filter fun e => match e.reply with | .len k => 2 ≤ k | _ => false).length,
    ((L.map Event.said).zip I).countP (fun p => p.1 ≠ p.2) + (I.length - L.length), (askSteps L).foldl max 0)

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

/-- `n` cells, seed `s`, 16 operations. Fails if an answer is wrong or if fewer than four are 2 or more. -/
def checkRun (n s : ℕ) : IO Unit := do
  let (len, asks, two, bad, most) := try_ (2 ^ 40) n s 16
  IO.println s!"n = {n}: {len} operations, {asks} queries, {two} answers of 2 or more, {bad} wrong; most steps of a query {most}"
  need (bad = 0 ∧ len = 16) "a wrong answer"
  need (4 ≤ two) "not exercised"

/-- The same with `K = 0`: fails if no answer is wrong. -/
def checkStop (n s : ℕ) : IO Unit := do
  let (len, _, _, bad, _) := try_ 0 n s 16
  IO.println s!"control, K = 0: {bad} of {len} wrong"
  need (0 < bad) "NOT NOTICED: the guard has given up"

end RangeLIS.BelowHalf.Frame.Tests
