module

public import RangeLIS.CubeOuter.TreeDefs
public meta import RangeLIS.CubeOuter.TreeDefs

/-!
# Row trees against brute force

Run: `lake build Tests.CubeTree`, 15 s. Random staircases on `0 … n`, `n < 14`: the entry of row `v` in column `j ≥ v` is a random number of
the row plus the number of random cells with `a ≤ v`, `b ≤ j`. The columns are given as two arrays (even, odd). Each trial builds a tree, changes
the entries of the rows `a ≤ v < b` by one, repairs with the marks `b, a` (not sorted), and asks for every column, outside the range too, with both
tie rules, in the new and in the old tree. The planted error leaves out one mark.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O1.Test

open RangeLIS RangeLIS.Steps

/-- brute force -/
def brute (m : ℤ → ℤ → Option ℤ) (rows : List ℤ) (tie : Bool) (j : ℤ) : Option (ℤ × ℤ) :=
  rows.foldl (fun o v => match m v j, o with
    | none, o => o
    | some x, none => some (x, v)
    | some x, some (y, u) => if y < x ∨ (y = x ∧ tie) then some (x, v) else some (y, u)) none

def rnd (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
/-- m v j for v ≤ j: f v + Σ cells (nonneg density in a ≤ v, b ≤ j) -/
def mkM (seed n : ℕ) : (ℤ → ℤ → Option ℤ) :=
  let f := Array.ofFn (n := n + 2) fun i => ((rnd (rnd (seed + i.val * 77)) / 65536 % 7 : ℕ) : ℤ)
  let at' := fun s => ((rnd (rnd s) / 65536 % (n + 1) : ℕ) : ℤ)
  let cells := (List.range n).map fun i => (at' (seed * 3 + i * 101), at' (seed * 5 + i * 1001))
  let cells := cells.filter fun c => c.2 % 2 = 0
  fun v j => if v ≤ j then some (f.getD v.toNat 0 + ((cells.filter fun c => decide (c.1 ≤ v ∧ c.2 ≤ j)).length : ℤ)) else none

def rd (m : ℤ → ℤ → Option ℤ) : ℤ → ℤ → Steps (Option ℤ) := fun v j => do tick; return m v j

/-- `ties`: columns where the two tie rules give different rows. -/
structure Ct where
  asks : ℕ := 0
  full : ℕ := 0
  bad : ℕ := 0
  oldBad : ℕ := 0
  ties : ℕ := 0
  maxAsk : ℕ := 0
  maxRepair : ℕ := 0
  deriving Repr

def trial (seed n : ℕ) (planted : Bool) (c : Ct) : Ct := Id.run do
  let m := mkM seed n
  let part := fun r => ((List.range (n + 1)).filter fun i => i % 2 = r).map fun (i : ℕ) => (i : ℤ)
  let rows := (List.range (n + 1)).filterMap fun i =>
    if rnd (rnd (seed + i * 13)) / 65536 % 3 = 0 then none else some (i : ℤ)
  let cs := [(part 0).toArray, (part 1).toArray]
  let t := O1.build (rd m) cs rows
  let a := (rnd (rnd (seed * 7)) / 65536 % (n + 1) : ℕ)
  let b := (rnd (rnd (seed * 11)) / 65536 % (n + 2) : ℕ)
  let d : ℤ := if seed % 2 = 0 then 1 else -1
  let m' := fun v j => (m v j).map fun x => if (a : ℤ) ≤ v ∧ v < b then x + d else x
  let mut c := c
  let t' := O1.repair (rd m') cs (if planted then [(a : ℤ)] else [(b : ℤ), (a : ℤ)]) t.val
  c := { c with maxRepair := max c.maxRepair t'.cost }
  for j in List.range (n + 3) do
    for tie in [true, false] do
      let j := (j : ℤ) - 1
      let o := O1.ask (rd m') tie t'.val j
      let w := brute m' rows tie j
      let o0 := O1.ask (rd m) tie t.val j
      let k1 := if w.isSome then 1 else 0
      let k2 := if o.val = w then 0 else 1
      let k3 := if o0.val = brute m rows tie j then 0 else 1
      let k4 := if brute m' rows true j = brute m' rows false j then 0 else 1
      c := ⟨c.asks + 1, c.full + k1, c.bad + k2, c.oldBad + k3, c.ties + k4, max c.maxAsk o.cost, c.maxRepair⟩
  return c

def runT (planted : Bool) : Ct := (List.range 400).foldl (fun c s => trial (s + 1) (s % 14) planted c) {}
/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  let c := runT false
  say s!"{(repr c).pretty (width := 1000)}" (c.bad + c.oldBad == 0 && c.ties > 2000)
  let b := (runT true).bad
  say s!"planted, one mark left out: {b} errors" (b > 100)
  IO.println "CUBE TREE OK"

end DynLIS.CubeOuter.O1.Test
