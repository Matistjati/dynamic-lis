module

public import RangeLIS.BelowHalf.RouteHighDefs
public import Tests.Lib.BelowRouteToy
public meta import RangeLIS.BelowHalf.RouteHighDefs
public meta import Tests.Lib.BelowRouteToy

/-!
# Part 8, sources inside pieces: one family against brute force

Random cuts, random sources in the order northwest at any even column from `0` to `X`, random toggles. The waves `es` for the sources strictly inside the piece of the toggled point come from
brute force. After every toggle: every vector at every cut, the points of every piece, and the reported changes of the last vectors. Pieces are those of `Tests/Lib/BelowRouteToy.lean`; they live for `T` toggles.
Fails if one is wrong, if no wave came from inside, passed on to a later piece, or met a new installation, or if a wrong variant is not noticed.

Wrong variants: 1 no waves, 2 the waves in the other order, 3 also waves for the sources at the end of the piece, 4 a line that begins inside a piece enters with `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.InnerTests

open Steps WaveLIS
open Toy (Tab Ver Name kit)

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

structure Count where
  runs : ℕ := 0
  edits : ℕ := 0
  sources : ℕ := 0
  inner : ℕ := 0
  waves : ℕ := 0
  passed : ℕ := 0
  fresh : ℕ := 0
  bad : ℕ := 0
deriving Repr

/-- The change between two vectors with the same start as one signed interval; `none` if it is not one. -/
def change (l hi : ℤ) (v v' : ℤ → ℤ) : Option Wave :=
  let ts := (List.range (hi + 1 - l).toNat).map fun k : ℕ => l + k
  let ds := ts.filter fun t => v' t ≠ v t
  match ds.head?, ds.getLast? with
  | some a, some b => let e : Wave := ⟨decide (v a < v' a), a, b⟩; if ts.all fun t => v' t = v t + e.at t then some e else none
  | _, _ => some .none

def vecOf (Z : List Point) (p : Point) (x : ℤ) : ℤ → ℤ := strip Z p.1 x p.2

def ok (R : Family Tab Ver Name) (Z : List Point) (X : ℤ) : Bool :=
  (R.lines.all fun L =>
    let vec (x : ℤ) := Tab.of L.src.2 R.hi (vecOf Z L.src x)
    let ss := R.slabs.filter fun s => decide (L.src.1 ≤ s.a)
    L.run.out == vec X && L.run.cells.length == ss.length && (L.run.cells.zip ss).all fun c => c.1.b == c.2.b && c.1.inp == vec c.2.a && c.1.name.w == vec c.2.a) &&
  R.slabs.all fun s => (s.pts.list).val == (Frame.mk s.a s.b R.lo R.hi).box Z

/-- `m` toggles on a grid with `k` columns. -/
def run (wrong k T m seed : ℕ) (C : Count) : Count := Id.run do
  let X : ℤ := 2 * k
  let mut C := { C with runs := C.runs + 1 }
  let mut r := rnd seed
  -- cuts at even columns, each with chance 1 / 3
  let mut cuts : List ℤ := []
  for i in List.range (k - 1) do
    r := rnd r
    if r / 512 % 3 = 0 then cuts := cuts ++ [2 * (i : ℤ) + 2]
  cuts := cuts ++ [X]
  -- sources: from the right to the left, heights increase
  let mut ps : List Point := []
  let mut y : ℤ := 0
  for i in List.range (k + 1) do
    r := rnd r
    if r / 512 % 2 = 0 ∧ y ≤ X then
      ps := ps ++ [(X - 2 * (i : ℤ), y)]
      y := y + 2 * (r / 4096 % 3 : ℕ) + 2
  -- the points at the birth
  let mut Z : List Point := []
  for i in List.range k do
    r := rnd r
    let h : ℤ := 2 * (r / 64 % k : ℕ) + 2
    if r / 4096 % 3 ≠ 0 ∧ ¬ Z.any (·.2 = h) then Z := Z ++ [(2 * (i : ℤ) + 2, h)]
  let Z₀ := Z
  let mk := fun (i : ℕ) (p : Point) (x : ℤ) => (pure (if wrong = 4 ∧ x ∈ cuts ∧ (ps[i]?.any fun q => !(q.1 ∈ cuts)) then Tab.of p.2 X (fun _ => 0) else Tab.of p.2 X (vecOf Z₀ p x)) : Steps Tab)
  let mut R := (Family.build kit mk 0 X 0 cuts ps Z).val
  C := { C with sources := C.sources + ps.length }
  if ¬ ok R Z X then C := { C with bad := C.bad + 1 }
  for _ in List.range m do
    r := rnd r
    let x : ℤ := 2 * (r / 64 % k : ℕ) + 2
    r := rnd r
    let h : ℤ := 2 * (r / 64 % k : ℕ) + 2
    let mv : Option (Point × Bool) := match Z.find? (·.1 = x) with
      | some z => some (z, false)
      | none => if Z.any (·.2 = h) then none else some ((x, h), true)
    match mv with
    | none => pure ()
    | some (z, up) =>
      let Z' := if up then (Z.filter fun p => decide (p.1 < z.1)) ++ z :: Z.filter fun p => decide (z.1 < p.1) else Z.erase z
      let s? := R.slabs.find? fun s => s.a < z.1 ∧ z.1 ≤ s.b
      let (a, b) := match s? with | some s => (s.a, s.b) | none => (0, 0)
      let qs := ps.filter fun p => decide (a < p.1 ∧ p.1 < b)
      let qs := if wrong = 3 then ps.filter fun p => decide (a < p.1 ∧ p.1 ≤ b) else qs
      let ws := qs.map fun p => change p.2 X (vecOf Z p b) (vecOf Z' p b)
      if ws.any Option.isNone then C := { C with bad := C.bad + 1 }
      let es := ws.map fun e => e.getD .none
      let es := if wrong = 1 then [] else if wrong = 2 then es.reverse else es
      let due := (s?.map (·.age + 1)).getD 0 = T
      let n := R.push kit T z up es
      let live := (es.filter fun e => e.lo ≤ e.hi).length
      C := { C with edits := C.edits + 1, inner := C.inner + qs.length, waves := C.waves + live, passed := C.passed + (if b < X then live else 0), fresh := C.fresh + (if due ∧ qs ≠ [] then 1 else 0) }
      -- the reported changes
      let told := (ps.zip n.val.2).all fun q => (List.range (X + 1 - q.1.2).toNat).all fun (i : ℕ) => vecOf Z' q.1 X (q.1.2 + i) = vecOf Z q.1 X (q.1.2 + i) + q.2.at (q.1.2 + i)
      R := n.val.1
      Z := Z'
      if ¬ (ok R Z X ∧ told ∧ n.val.2.length = ps.length) then C := { C with bad := C.bad + 1 }
  return C

def rep (N : ℕ) (f : ℕ → Count → Count) : Count := (List.range N).foldl (fun C n => f (rnd (7919 * n + 13)) C) {}

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

#eval show IO Unit from do
  let c := rep 60 fun s C => run 0 7 3 30 s (run 0 5 2 30 s (run 0 9 4 30 s C))
  IO.println s!"{repr c}"
  need (c.bad = 0) "a family with sources inside its pieces"
  need (1000 ≤ c.edits ∧ 500 ≤ c.waves ∧ 100 ≤ c.passed ∧ 100 ≤ c.fresh ∧ c.waves < c.inner) "not exercised"
  for (w, s) in [(1, "no waves"), (2, "the other order"), (3, "also at the end of the piece"), (4, "enter with zero")] do
    let c := rep 20 fun s C => run w 7 3 30 s C
    IO.println s!"planted: {s}, {c.bad} wrong"
    need (0 < c.bad) s!"NOT NOTICED: {s}"

#eval IO.println "BELOW Inner OK"

end RangeLIS.BelowHalf.Route.InnerTests
