module

public import Tests.Lib.BelowDuoRev
public import RangeLIS.BelowHalf.LeafTermDefs
public meta import Tests.Lib.BelowDuoRev
public meta import RangeLIS.BelowHalf.LeafTermDefs

/-!
# Errors that runs of the whole program hardly see

Here are the two parts for which there was no other test:

1. The test of the two levels by the authors of the programs is `Tests/BelowHigh.lean`.
2. **The points of a leaf at a new installation** (`mergeS`) alone: two columns, three heights, every start and every sequence of at most four phases. Planted: `outs` is taken away by the column
   only. For this to matter, a column has to change its height between two installations.

Fails if something is wrong, if a case did not occur, or if a planted error is not noticed.
-/

@[expose] public section

open RangeLIS.BelowHalf.DuoRev in
#eval show IO Unit from do
  let (right, there, seen) ← check 0 5 (List.range' 1 (names.length - 1))
  unless right do throw <| IO.userError "FAILED: WRONG: the two levels"
  unless there do throw <| IO.userError "FAILED: did not occur: changes from inside, or new installations"
  unless seen do throw <| IO.userError "FAILED: NOT NOTICED: see the list"

namespace RangeLIS.BelowHalf.BlindTests

open Steps WaveLIS
open _root_.RangeLIS.BelowHalf.Frame

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

/-- `lessS` by the column only. -/
def lessCol : List Point → List Point → List Point
  | [], _ => []
  | A, [] => A
  | z :: A, b :: B => if z.1 = b.1 then lessCol A B else z :: lessCol A (b :: B)

def mergeCol (base ins outs : List Point) : List Point := lessCol (msort lexLe 100 (ins ++ base)).1 (msort lexLe 100 outs).1

def sites : List Point := [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3)]

/-- Checked, sequences in which a column has another height at the end, wrong for `mergeS`, wrong for `mergeCol`. -/
abbrev Tally := ℕ × ℕ × ℕ × ℕ

/-- All sequences of at most `m` phases from the points `Z`, which are sorted by the column. -/
def every (base : List Point) : ℕ → List Point → List Point → List Point → Tally → Tally
  | m, Z, ins, outs, (n, v, e, e') =>
    let moved := Z.any fun z => base.any fun w => decide (z.1 = w.1 ∧ z.2 ≠ w.2)
    let c : Tally := (n + 1, v + (if moved then 1 else 0), e + (if (mergeS base ins outs).val = Z then 0 else 1), e' + (if mergeCol base ins outs = Z then 0 else 1))
    match m with
    | 0 => c
    | m + 1 => sites.foldl (fun c z =>
        if Z.contains z then every base m (Z.erase z) ins (z :: outs) c
        else if Z.any fun w => decide (w.1 = z.1 ∨ w.2 = z.2) then c
        else every base m ((Z.filter fun w => decide (w.1 < z.1)) ++ z :: Z.filter fun w => decide (z.1 < w.1)) (z :: ins) outs c) c

#eval show IO Unit from do
  let starts : List (List Point) := [] :: sites.map (fun z => [z]) ++ (sites.flatMap fun z => sites.filterMap fun w => if z.1 < w.1 ∧ z.2 ≠ w.2 then some [z, w] else none)
  let (n, v, e, e') := starts.foldl (fun c Z => every Z 4 Z [] [] c) (0, 0, 0, 0)
  IO.println s!"new installations: {starts.length} starts, {n} sequences, a column with another height in {v}; {e} wrong. Planted: points taken away by the column only, {e'} wrong"
  need (e = 0) "WRONG: the points of a leaf at a new installation"
  need (0 < v) "did not occur: a column with another height"
  need (0 < e') "NOT NOTICED: points taken away by the column only"

end RangeLIS.BelowHalf.BlindTests

#eval IO.println "BELOW Blind OK"
