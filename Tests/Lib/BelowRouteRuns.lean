module

public import RangeLIS.BelowHalf.ReplayDefs
public import Tests.Lib.BelowRouteToy
public meta import RangeLIS.BelowHalf.ReplayDefs
public meta import Tests.Lib.BelowRouteToy

/-!
# Parts 8 and 9, whole terms against brute force (used by `Tests/BelowRoute.lean`, `Tests/BelowHigh.lean`)

Doubled grids: points at even places, `X = Y = 2 k`. After every edit: every vector at every cut of every family, all answers of the term, and the greatest age of a piece.
Pieces are those of `BelowRouteToy.lean`. The numbers are small (`T`, `D`, width), so new installations and captures are frequent.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.TermTests

open Steps WaveLIS
open Toy (Tab Ver Tkt Name kit)

def oracle : Start (List Point × List Point) Tab where
  build ps Z := return (ps, Z)
  root hi o i p x := return if o.1[i]? = some p then Tab.of p.2 hi (strip o.2 p.1 x p.2) else default

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- A toggle in the span `(lo, hi]` of the grid with `k` columns; heights stay different. -/
def toggle (k : ℕ) (lo hi : ℤ) (Z : List Point) (r : ℕ) : Option (Point × Bool) :=
  let x : ℤ := 2 * (r / 64 % k : ℕ) + 2
  match Z.find? (·.1 = x) with
  | some z => some (z, false)
  | none => let y : ℤ := 2 * (r / 4096 % k : ℕ) + 2; if Z.any (·.2 = y) ∨ y ≤ lo ∨ hi < y then none else some ((x, y), true)

def act (Z : List Point) (z : Point) (up : Bool) : List Point :=
  if up then (Z.filter fun p => decide (p.1 < z.1)) ++ z :: Z.filter fun p => decide (z.1 < p.1) else Z.erase z

def start (k : ℕ) (lo hi : ℤ) : ℕ → ℕ → List Point → List Point × ℕ
  | 0, r, Z => (Z, r)
  | m + 1, r, Z => start k lo hi m (rnd r) (match toggle k lo hi Z r with | some (z, up) => act Z z up | none => Z)

/-- Every vector of the family is right for the points `Z`. -/
def famOk (R : Family Tab Ver Name) (Z : List Point) (X : ℤ) : Bool :=
  (R.lines.all fun L =>
    let vec (x : ℤ) := Tab.of L.src.2 R.hi (strip Z L.src.1 x L.src.2)
    L.run.out == vec X && L.run.cells.length == (R.slabs.filter fun s => decide (L.src.1 ≤ s.a)).length &&
      (L.run.cells.zip (R.slabs.filter fun s => decide (L.src.1 ≤ s.a))).all fun c => c.1.b == c.2.b && c.1.inp == vec c.2.a && c.1.name.w == vec c.2.a) &&
  R.slabs.all fun s => (s.pts.list).val == (Frame.mk s.a s.b R.lo R.hi).box Z && s.ver.Z == (Frame.mk s.a s.b R.lo R.hi).box Z

structure Count where
  runs : ℕ := 0
  lines : ℕ := 0
  atEnd : ℕ := 0
  asked : ℕ := 0
  marked : ℕ := 0
  fresh : ℕ := 0
  age : ℕ := 0
  drops : ℕ := 0
  bad : ℕ := 0
deriving Repr

def ages (R : Family Tab Ver Name) : List ℕ := R.slabs.map (·.age)

/-- A high term with one layer for each rank. `k'`: 0 the program, 1 the reflected family is never changed, 2 no new installations. -/
def high (k' k T : ℕ) (lo hi d : ℤ) (m seed : ℕ) (C : Count) : Count := Id.run do
  let X : ℤ := 2 * k
  let mut C := { C with runs := C.runs + 1 }
  let s := start k lo hi (3 * k) seed []
  let mut Z := s.1
  let mut r := s.2
  let H := (strip Z 0 X lo hi).toNat
  let mut Q := (High.build kit oracle (1 + seed / 64 % 2) d X X lo hi Z ((List.range H).map fun h => (BelowHalf.level Z (h + 1)).reverse)).val
  for _ in List.range m do
    r := rnd r
    match toggle k lo hi Z r with
    | none => pure ()
    | some (z, up) =>
      Z := act Z z up
      let Q' := (High.push kit (if k' = 2 then 1000 else T) Q z up).val
      Q := if k' = 1 then { Q' with layers := (Q'.layers.zip Q.layers).map fun p => ⟨p.1.fwd, p.2.rot⟩ } else Q'
      let Zr := (turnS X X Z).val
      for L in Q.layers do
        C := { C with lines := C.lines + L.fwd.main.lines.length, atEnd := C.atEnd + (L.rot.main.lines.filter fun p => p.src.1 = 0).length, age := max C.age ((ages L.fwd.main ++ ages L.rot.main).foldl max 0),
                      fresh := C.fresh + ((L.fwd.main.slabs.filter fun s => s.a < z.1 ∧ z.1 ≤ s.b ∧ s.age = 0)).length }
        if !(famOk L.fwd.main Z X && famOk L.rot.main Zr X) then C := { C with bad := C.bad + 1 }
      for i in List.range (hi - lo + 1).toNat do
        for j in List.range (hi - lo + 1).toNat do
          let i : ℤ := lo + i
          let j : ℤ := lo + j
          if i ≤ j then
            let best := (Q.layers.map fun L => ((L.fwd.main.lines.filter fun p => i ≤ p.src.2 ∧ p.src.2 ≤ j).map fun p => through Z 0 X p.src i j).foldl max 0).foldl max 0
            C := { C with asked := C.asked + 1, marked := C.marked + if best = strip Z 0 X i j then 1 else 0 }
            if (High.ask kit Q i j).val ≠ best then C := { C with bad := C.bad + 1 }
  return C

/-- A low term. -/
def low (k T D : ℕ) (l c w d : ℤ) (m seed : ℕ) (C : Count) : Count := Id.run do
  let X : ℤ := 2 * k
  let mut C := { C with runs := C.runs + 1 }
  let s := start k l w (3 * k) seed []
  let mut Z := s.1
  let mut r := s.2
  let mut Q := (Low.build kit oracle T d X X l c w Z).val
  for _ in List.range m do
    r := rnd r
    match toggle k l w Z r with
    | none => pure ()
    | some (z, up) =>
      Z := act Z z up
      let old := ages Q.fwd
      Q := (Q.push kit T D z up).val
      C := { C with lines := C.lines + 1, age := max C.age ((ages Q.fwd ++ ages Q.rot).foldl max 0), drops := C.drops + if Q.count = 0 then Q.saved.size else 0,
                    fresh := C.fresh + ((old.zip (ages Q.fwd)).filter fun p => p.2 = 0 ∧ 0 < p.1).length }
      if !(famOk Q.fwd Z X && famOk Q.rot (turnS X X (Z.filter fun z => decide (z.2 ≤ c))).val X) then C := { C with bad := C.bad + 1 }
      for i in List.range (c - l + 1).toNat do
        for j in List.range (w - c + 1).toNat do
          C := { C with asked := C.asked + 1 }
          if (Q.ask kit (l + i) (c + j)).val ≠ strip Z 0 X (l + i) (c + j) then C := { C with bad := C.bad + 1 }
  return C

def leaf (k T : ℕ) (lo hi : ℤ) (m seed : ℕ) (C : Count) : Count := Id.run do
  let X : ℤ := 2 * k
  let mut C := { C with runs := C.runs + 1 }
  let s := start k lo hi (3 * k) seed []
  let mut Z := s.1
  let mut r := s.2
  let mut Q := (Leaf.build kit oracle X lo hi Z).val
  for _ in List.range m do
    r := rnd r
    match toggle k lo hi Z r with
    | none => pure ()
    | some (z, up) =>
      Z := act Z z up
      Q := (Q.push kit T z up []).val.1
      C := { C with age := max C.age ((ages Q).foldl max 0) }
      for i in List.range (hi - lo + 1).toNat do
        for j in List.range (hi - lo + 1).toNat do
          if i ≤ j then
            C := { C with asked := C.asked + 1 }
            if (Leaf.ask kit Q (lo + i) (lo + j)).val ≠ strip Z 0 X (lo + i) (lo + j) then C := { C with bad := C.bad + 1 }
  return C

def rep (N : ℕ) (f : ℕ → Count → Count) : Count := (List.range N).foldl (fun C n => f (rnd (7919 * n + 13)) C) {}

end RangeLIS.BelowHalf.Route.TermTests
