module

public import RangeLIS.Lower.Reduction
public meta import RangeLIS.Lower.Reduction

/-!
# Helpers for the lower-bound and deficiency smoke tests

`lisP` is patience sorting (O(n·LIS)); the spec's `lis` enumerates all sublists and is
unusable beyond about 16 elements. `lisP` is **not proved** equal to `lis`: the `#eval`
below compares them on every list over `{0,1,2}` of length ≤ 7 and on 400 random lists of
length ≤ 12, and each gadget smoke file also runs the spec's `rangeLis` itself on its
smallest instances.
-/

@[expose] public section

namespace Smoke.Lower
open RangeLIS RangeLIS.Lower

/-- insert into the tails list (strict LIS: replace the first tail `≥ x`) -/
def ins (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | t :: ts => if x ≤ t then x :: ts else t :: ins x ts

/-- patience sorting -/
def lisP (l : List ℤ) : ℕ := (l.foldl (fun ts x => ins x ts) []).length

/-- `rangeLis` with `lisP` in place of the spec's `lis` (same `seg`, same `vals`). -/
def rangeLisP (a : Arr) (l r : ℕ) : ℕ := lisP (vals (seg a l (r + 1)))

/-- bit `k` of `code` -/
def bit (code k : ℕ) : Bool := code.testBit k

/-- the `C × R` matrix with row-major code `code` -/
def matOf (R : ℕ) (code : ℕ) : ℕ → ℕ → Bool := fun j i => bit code (j * R + i)

/-- the vector with code `code` -/
def vecOf (code : ℕ) : ℕ → Bool := fun i => bit code i

/-- a small deterministic generator -/
def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

def allLists : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (allLists n) ++ ((allLists n).filter (·.length = n)).flatMap fun l =>
      [0, 1, 2].map (· :: l)

def randList (seed : ℕ) : List ℤ :=
  let n := lcg seed / 65536 % 13
  (List.range n).map fun k => ((lcg (seed * 1000 + k + 7) / 65536 % 5 : ℕ) : ℤ)

end Smoke.Lower

open Smoke.Lower RangeLIS in
#eval
  let ls := allLists 7
  let rs := (List.range 400).map randList
  s!"lisP vs spec lis: {ls.length} exhaustive lists, mismatches " ++
  s!"{(ls.filter fun l => lis l != lisP l).length}; {rs.length} random lists (max length " ++
  s!"{(rs.map List.length).foldr max 0}), mismatches {(rs.filter fun l => lis l != lisP l).length}"
