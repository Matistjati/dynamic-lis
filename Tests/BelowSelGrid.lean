module

public import RangeLIS.BelowHalf.SelGridDefs
public meta import RangeLIS.BelowHalf.SelGridDefs

/-!
# Tests of the selectors of the grid against brute force

Random partial permutations as points, names with weights that do not decrease, starts of names also before and after the sites. Scores by dynamic programming. A
reader that is asked for an entry that does not exist returns a huge number.

1. **Short rows** (`buildShort`), as triangle and as rectangle: every question, and the number of switches against the number of points.
2. **Two legs** (`buildLegs`) through every kind of antichain of marks, points or not, one or many: the marks of every question, and the sites of `Two.sites` against
   all pairs of a site and a mark.
3. **Wrong variants**: 1 no run ends at the heights of the points; 2 the first mark of a name is that of its start, also if the start lies after all sites; 3 the sites
   of the first best mark only.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf.Sel RangeLIS.Steps
open DynLIS.CubeOuter (lg)

namespace SelTestsGrid

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096
def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg
def range (l h : ℤ) : List ℤ := (List.range (h + 1 - l).toNat).map fun i => l + (i : ℕ)

/-- The longest chain in `(u, v]`; the points are given by column. -/
def dist (Z : List (ℤ × ℤ)) (u v : ℤ × ℤ) : ℤ := Id.run do
  let mut ends : List (ℤ × ℤ) := []
  for z in Z do
    if u.1 < z.1 ∧ z.1 ≤ v.1 ∧ u.2 < z.2 ∧ z.2 ≤ v.2 then
      ends := (z.2, ((ends.filter fun e => e.1 < z.2).map Prod.snd).foldl max 0 + 1) :: ends
  return (ends.map Prod.snd).foldl max 0

/-- Points in the columns `1 … k` with different heights in `1 … h`. -/
def points (s k h : ℕ) : List (ℤ × ℤ) := Id.run do
  let mut free := List.range h; let mut Z := []
  for x in [0:k] do
    if rnd (s * 31 + x) % 5 ≠ 0 ∧ free ≠ [] then
      let y := free.getD (rnd (s * 77 + x) % free.length) 0
      free := free.erase y; Z := ((x : ℤ) + 1, (y : ℤ) + 1) :: Z
  return Z.reverse

/-- Weights of the names `0 … N - 1`, not decreasing in the site, with increasing differences; starts of the names. -/
def weights (s N m : ℕ) : Array (Array ℤ) × Array ℤ := Id.run do
  let mut F := #[]; let mut acc : Array ℤ := Array.replicate m 0
  for i in [0:N] do
    let mut run : ℤ := 0; let mut row := #[]
    for z in [0:m] do
      run := run + (if rnd (s * 13 + 40 * i + z) % 4 == 0 then 1 else 0 : ℕ)
      acc := acc.set! z (acc.getD z 0 + run); row := row.push (acc.getD z 0 - (rnd (s + i) % 3 : ℕ))
    F := F.push row
  return (F, ((List.range N).map fun j => (rnd (s * 5 + 7 * j) % (m + 3) : ℕ) - (1 : ℤ)).mergeSort.toArray)

def switches : Tree → ℕ
  | .one _ _ => 0
  | .two _ _ sw p q => sw.size + switches p + switches q

def depth : Tree → ℕ
  | .one _ _ => 0
  | .two _ _ _ p q => max (depth p) (depth q) + 1

/-- Maximum, first and last over a list of values with places. -/
def extremes (l : List (ℤ × ℤ)) : Option (ℤ × ℤ × ℤ) :=
  let v := (l.map Prod.fst).foldl max (-1000000)
  match l.filter fun p => p.1 = v with
  | [] => none
  | p :: r => some (v, r.foldl (fun m q => min m q.2) p.2, r.foldl (fun m q => max m q.2) p.2)

/-! ### Short rows -/

def short (bug s : ℕ) : Bool × Bool × ℕ × ℕ := Id.run do
  let k := 2 + s % 8; let h := 3 + rnd s % 7; let Z := points s k h
  let tri := s % 2 == 0
  let s1 : ℤ := if tri then h else h / 2
  let v : ℤ := if tri then 0 else s1 + 1
  let N := 1 + s % 5; let (F, lo) := weights s N (s1 + 1).toNat
  let B : Frame := ⟨0, N - 1, 0, s1, h⟩
  let low := fun i : ℤ => lo.getD i.toNat 0
  let f := fun i z : ℤ => (F.getD i.toNat #[]).getD z.toNat 0
  let S := shortSrc (fun i z => return if 0 ≤ i ∧ i < N ∧ low i ≤ z ∧ 0 ≤ z ∧ z ≤ s1 then f i z else 1000000) (fun i => return low i)
    (fun z x => return if 0 ≤ z ∧ z ≤ s1 ∧ max v z ≤ x ∧ x ≤ h then dist Z (0, z) (k, x) else 3000000 - 777 * x) v
  let T := (if bug = 1 then Tree.build S B [] else buildShort S B Z).val
  let mut ok := true; let mut asked := 0
  for i in range 0 (N - 1) do
    for x in range (v - 1) h do
      for a in range (-1) s1 do
        for b in range a (s1 + 1) do
          let t := extremes (((range a b).filter fun z => 0 ≤ z ∧ z ≤ s1 ∧ low i ≤ z ∧ max v z ≤ x).map fun z => (f i z + dist Z (0, z) (k, x), z))
          ok := ok && (T.read S B i x a b).val == t; asked := asked + 1
  return (ok, switches T ≤ Z.length * (1 + depth T), asked, switches T)

/-! ### Two legs -/

/-- The height of the mark in column `c`, above `y`: a point of `Z` if there is one near, or any vertex; above `h` for no mark. -/
def markIn (s : ℕ) (Z : List (ℤ × ℤ)) (h : ℕ) (c y : ℤ) : ℤ :=
  match Z.filter fun z => z.1 = c ∧ y < z.2 ∧ z.2 ≤ y + 4 with
  | z :: _ => z.2
  | [] => if rnd (s * 17 + c.toNat) % 2 = 0 then y + 1 + (rnd (s * 19 + c.toNat) % 3 : ℕ) else (h : ℤ) + 1

/-- Marks of increasing height and decreasing column: some points of `Z`, and some vertices that are not points. -/
def marks (s : ℕ) (Z : List (ℤ × ℤ)) (k h : ℕ) : List (ℤ × ℤ) := Id.run do
  let mut out : List (ℤ × ℤ) := []; let mut y : ℤ := -1
  for t in [0:k + 1] do
    let u := markIn s Z h ((k : ℤ) - (t : ℤ)) y
    if u ≤ (h : ℤ) then
      out := ((k : ℤ) - (t : ℤ), u) :: out
      y := u
  return if out = [] then [(0, h)] else out.reverse

def legs (bug s : ℕ) : Bool × Bool × ℕ × ℕ × ℕ := Id.run do
  let k := 3 + s % 8; let h := 4 + rnd s % 7; let Z := points s k h
  let ms := (marks s Z k h).toArray; let p1 : ℤ := ms.size - 1
  let s1 : ℤ := h / 2 + s % 2; let v : ℤ := s1 + (s / 2 % 2 : ℕ)
  let N := 1 + s % 5; let (F, lo) := weights s N (s1 + 1).toNat
  let B : Frame2 := ⟨0, N - 1, 0, s1, 0, p1, h⟩
  let low := fun i : ℤ => lo.getD i.toNat 0
  let f := fun i z : ℤ => (F.getD i.toNat #[]).getD z.toNat 0
  let mk := fun p : ℤ => ms.getD p.toNat (0, 0)
  let L := legSrc (fun i z => return if 0 ≤ i ∧ i < N ∧ low i ≤ z ∧ 0 ≤ z ∧ z ≤ s1 then f i z else 1000000) (fun i => return low i)
    (fun z p => return if 0 ≤ z ∧ z ≤ s1 ∧ 0 ≤ p ∧ p ≤ p1 ∧ z ≤ (mk p).2 then dist Z (0, z) (mk p) else 3000000 - 777 * p)
    (fun p x => return if 0 ≤ p ∧ p ≤ p1 ∧ max v (mk p).2 ≤ x ∧ x ≤ h then dist Z (mk p) (k, x) else 5000000 - 777 * x) (fun p => return (mk p).2) 0 p1 v
  let L' : Layer := if bug = 2 then { L with low := fun i => do let l ← L.low i; return l } else L
  let es := if bug = 1 then [] else (edges 0 s1 Z).val
  let src2 := fun t => if bug = 2 then { L.src2 B t with low := fun i => do let l ← L.low i; L.up (max l 0) } else L.src2 B t
  let T : Two := if bug = 2 then let t := (Tree.build L'.src1 B.one es).val; ⟨t, (Tree.build (src2 t) B.two (range 1 p1)).val⟩ else (Two.build L B es).val
  let mut ok := true; let mut asked := 0; let mut wide := 0
  for i in range 0 (N - 1) do
    let G := fun p => extremes (((range 0 s1).filter fun z => low i ≤ z ∧ z ≤ (mk p).2).map fun z => (f i z + dist Z (0, z) (mk p), z))
    for x in range (v - 1) h do
      for a in range (-1) p1 do
        for b in range a (p1 + 1) do
          let t := extremes ((range (max a 0) (min b p1)).filterMap fun p => if max v (mk p).2 ≤ x then (G p).map fun g => (g.1 + dist Z (mk p) (k, x), p) else none)
          ok := ok && (T.two.read (src2 T.one) B.two i x a b).val == t; asked := asked + 1
      let all := extremes ((range 0 s1).flatMap fun z => (range 0 p1).filterMap fun p =>
        if low i ≤ z ∧ z ≤ (mk p).2 ∧ max v (mk p).2 ≤ x then some (f i z + dist Z (0, z) (mk p) + dist Z (mk p) (k, x), z) else none)
      let r := if bug = 3 then (T.read L B i x 0 p1).val.bind fun q => ((T.one.read L.src1 B.one i q.2.1 0 s1).val.map fun y => (q.1, y.2)) else if bug = 2 then all else (T.sites L B i x).val
      ok := ok && r == all
      match all with | some a => if a.2.1 ≠ a.2.2 then wide := wide + 1 | none => pure ()
  return (ok, switches T.one ≤ Z.length * (1 + depth T.one) ∧ switches T.two ≤ p1 + 2 * Z.length * depth T.two, asked, wide, ms.size)

#eval show IO Unit from do
  let mut asked := 0; let mut sws := 0
  for s in [1:241] do
    let r := short 0 s
    need r.1 s!"short {s}"; need r.2.1 s!"short switches {s}"; asked := asked + r.2.2.1; sws := sws + r.2.2.2
  IO.println s!"short rows: 240 grids, {asked} questions, {sws} switches"
  let mut got := 0; let mut wide := 0; let mut ms := 0
  for s in [1:241] do
    let r := legs 0 s
    need r.1 s!"legs {s}"; need r.2.1 s!"legs switches {s}"; got := got + r.2.2.1; wide := wide + r.2.2.2.1; ms := ms + r.2.2.2.2
  IO.println s!"legs: 240 layers, {ms} marks, {got} questions, {wide} with two best sites or more"
  need (300 ≤ wide ∧ 500 ≤ ms) "too easy"
  for (name, f) in ([("short 1", fun s => (short 1 s).1), ("legs 1", fun s => (legs 1 s).1), ("legs 2", fun s => (legs 2 s).1),
      ("legs 3", fun s => (legs 3 s).1)] : List (String × (ℕ → Bool))) do
    let seen := ((List.range 120).filter fun s => !(f (s + 1))).length
    IO.println s!"wrong variant {name}: noticed in {seen} of 120"
    need (5 ≤ seen) "wrong variant not noticed"

#eval IO.println "BELOW SelGrid OK"

end SelTestsGrid
