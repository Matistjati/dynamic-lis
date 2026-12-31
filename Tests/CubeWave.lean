module

public import RangeLIS.CubeBlock.WaveDefs
public meta import RangeLIS.CubeBlock.WaveDefs

/-!
# The wave through a strip against brute force

Run: `lake build Tests.CubeWave`, 20 s.

Random strips with random points, sources below `P` and probes that try every row. `edit` for every point of the strip and `pass` for every
point before it, for every source; each answer is compared with the scores of all columns of `Q`. Printed: numbers of cases,
of answers that are not empty, of answers of `pass` that lost columns, of columns without changed rows inside the searches.
Planted errors: a look-up that does not move on to a column with changed rows, and one search only.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K7.Test

open WaveLIS DirectLIS CubeOuter RangeLIS Steps

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def rnd (s k : ℕ) : ℕ := (s / 65536) % k

/-- A cut as the array of its positions. -/
def cutOf (X Y : ℕ) (s : ℕ) : Array ℤ × ℕ := Id.run do
  let mut s := s; let mut x := X; let mut y := Y; let mut a : Array ℤ := #[(X : ℤ)]
  for _ in [0:X + Y] do
    s := next s
    if y == 0 || (x > 0 && rnd s (x + y) < x) then x := x - 1 else y := y - 1
    a := a.push (x : ℤ)
  return (a, s)

def pts (X Y : ℕ) (s : ℕ) : Grid × ℕ := Id.run do
  let mut s := s; let mut l : Grid := []; let mut used : List ℕ := []
  for x in [1:X + 1] do
    s := next s
    let y := rnd s Y + 1
    s := next s
    if !used.contains y && rnd s 5 != 0 then l := l ++ [((x : ℤ), (y : ℤ))]; used := y :: used
  return (l, s)

def rng (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map fun (k : ℕ) => a + k

def best (l : List ℤ) : Option ℤ := l.foldl (fun o x => match o with | none => some x | some y => some (max x y)) none

structure Tally where
  edits : ℕ := 0
  passes : ℕ := 0
  spans : ℕ := 0
  lost : ℕ := 0
  gaps : ℕ := 0
  bad : ℕ := 0
  worst : ℕ := 0
  deriving Repr

def okSpan (X Y : ℤ) (Q : ℤ → ℤ) (lo hi : Grid) (p : Point) (o : Span) : Bool := (rng (-X) Y).all fun t =>
  !decide (p ≤ vertex Q t) || (score hi p (vertex Q t) == score lo p (vertex Q t) +
    match o with | none => 0 | some I => if I.1 ≤ t ∧ t ≤ I.2 then 1 else 0)

/-- The span of the columns that gained. -/
def spanOf (X Y : ℤ) (C : ℤ → ℤ) (lo hi : Grid) (p : Point) : Span :=
  let l := (rng (-X) Y).filter fun t => decide (p ≤ vertex C t) && score hi p (vertex C t) != score lo p (vertex C t)
  match l.head?, l.getLast? with | some a, some b => some (a, b) | _, _ => none

abbrev Edit := ℕ → ℤ → ℤ → (ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)) → List Point → (ℤ → Steps ℤ) → List (ℤ × ℤ × ℤ) → Steps (List Span)

def one (ed : Edit) (X Y : ℕ) (s : ℕ) (T : Tally) : Tally × ℕ := Id.run do
  let mut T := T
  let (c, s) := cutOf X Y s; let (d, s) := cutOf X Y s; let (hi, s) := pts X Y s
  let P : ℤ → ℤ := fun t => min (c.getD (t + X).toNat 0) (d.getD (t + X).toNat 0)
  let Q : ℤ → ℤ := fun t => max (c.getD (t + X).toNat 0) (d.getD (t + X).toNat 0)
  let mut s := s; let mut src : List Point := []
  for _ in [0:3] do
    s := next s
    let v := vertex P (rnd s (X + Y + 1) - X); s := next s
    let p : Point := (max 0 (v.1 - rnd s (X + 1)), max 0 (v.2 - rnd (next s) (Y + 1)))
    src := src ++ [p]
  let V := rng (-X) Y; let E := rng (-X) (Y - 1)
  let f : ℕ → ℤ → ℤ := fun i w => score hi (src.getD i (0, 0)) (vertex P w)
  let F := (Array.range src.length).map fun i => (V.map (f i)).toArray
  let m := (V.map fun w => (V.map fun t => mat P Q hi w t).toArray).toArray
  let pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ) := fun i t a b => do
    tick
    return best ((V.filter fun w => decide (a ≤ w ∧ w ≤ b ∧ src.getD i (0, 0) ≤ vertex P w ∧ vertex P w ≤ vertex Q t)).map fun (w : ℤ) =>
      (F.getD i #[]).getD (w + X).toNat 0 + (m.getD (w + X).toNat #[]).getD (t + X).toNat 0)
  let q : ℤ → Steps ℤ := fun t => do tick; return Q t
  for z in hi do
    let lo := hi.erase z
    if Past P z ∧ ¬ Past Q z then
      let col := fun (Z : Grid) (e : ℤ) => (E.find? fun c => raw (mat P Q Z) e c == 1).getD 0
      let mv := (E.map fun e => (e, col lo e, col hi e)).filter fun m => m.2.1 != m.2.2
      let out := ed (X + Y) X Y pr src q mv.reverse
      let cost := out.cost
      let r := (bothS mv).val
      T := { T with gaps := T.gaps + (V.filter fun t => (lookS Y r.1 r.2 t).val.1 != t).length }
      for i in [0:src.length] do
        let o := out.val.getD i none
        T := { T with edits := T.edits + 1, spans := T.spans + (if o.isSome then 1 else 0), worst := max T.worst cost }
        unless okSpan X Y Q lo hi (src.getD i (0, 0)) o do T := { T with bad := T.bad + 1 }
    else if ¬ Past P z then
      for i in [0:src.length] do
        let p := src.getD i (0, 0)
        if let some (a, b) := spanOf X Y P lo hi p then
          let out := passS (X + Y) X Y (pr i) p q a b
          let cost := out.cost
          let o := out.val
          if o.isSome then T := { T with spans := T.spans + 1 } else T := { T with lost := T.lost + 1 }
          T := { T with passes := T.passes + 1, worst := max T.worst cost }
          unless okSpan X Y Q lo hi p o do T := { T with bad := T.bad + 1 }
  return (T, s)

def run (ed : Edit) (X Y k : ℕ) (seed : ℕ) : Tally := Id.run do
  let mut T : Tally := {}; let mut s := seed
  for _ in [0:k] do
    let (T', s') := one ed X Y s T
    T := T'; s := s'
  return T

/-- Planted error: columns without changed rows are not skipped. -/
def editStay : Edit := fun _ X Y pr src q mv => do
  let r ← bothS mv
  eachS X Y pr q (fun t => do let g ← lookS Y r.1 r.2 t; return if Y < g.1 then g else (t, g.2)) 0 src

/-- Planted error: the rows after the changed ones are not looked at. -/
def editHalf : Edit := fun _ X Y pr src q mv => do
  let r ← bothS mv
  eachS X Y pr q (fun t => do let g ← lookS Y r.1 r.2 t; return (g.1, g.2.1, Y)) 0 src

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  for (x, y, k, s) in [(5, 5, 1500, 1), (7, 7, 400, 7), (9, 6, 200, 9)] do
    let c := run waveOps.edit x y k s
    say s!"{(repr c).pretty (width := 1000)}" (c.bad == 0 && c.edits > 500 && c.passes > 500 && c.spans > 1000 && c.lost > 10 && c.gaps > 1000)
  let b := (run editStay 6 6 60 7).bad
  say s!"planted, columns without changed rows are not skipped: {b} errors" (b > 0)
  let b := (run editHalf 6 6 60 7).bad
  say s!"planted, one search only: {b} errors" (b > 0)
  IO.println "CUBE WAVE OK"

end DynLIS.CubeBlock.K7.Test
