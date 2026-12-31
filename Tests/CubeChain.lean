module

public import RangeLIS.CubeOuter.ChainDefs
public meta import RangeLIS.CubeOuter.ChainDefs

/-!
# The chain of blocks against brute force

Run: `lake build Tests.CubeChain`, 15 s.

The chain of blocks runs over blocks that compute everything by brute force and check what the contracts of parts 5 and 6 demand of the caller:
the profiles that they are given, the kind and the place of the change, the age, the finder, the points at a build. Where nothing changes a
block reports an empty interval, not `none`. After every assignment the answer, all tails and all blocks are compared with the array.
Printed: runs, assignments, builds after the start, events, calls of `external`, of these the ones where the change stopped in the block, violated
demands, wrong states, most steps of one assignment that are not steps of a block or of a build. Planted errors: a clock one event late; intervals
that are not tested for being empty.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O7.Test

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.SqrtAlg (rankS)

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def rnd (s k : ℕ) : ℕ := (s / 65536) % k

def flis (l : List ℤ) : ℕ := (l.foldl (fun (t : List ℤ) y => (t.takeWhile (· < y)) ++ y :: (t.dropWhile (· < y)).drop 1) []).length

structure Stub where
  X : List Point
  D : Array ℤ
  age : ℕ
  bad : ℕ
  calls : ℕ
  stopped : ℕ
  events : ℕ

section
variable (T B : ℕ)

def range (B : ℕ) : List ℤ := (List.range (2 * B + 3)).map fun (i : ℕ) => (i : ℤ) - B - 1
def ix (B : ℕ) (i : ℤ) : ℕ := (i + B + 1).toNat
def table (B : ℕ) (d : ℤ → Run ℤ) : Array ℤ := ((range B).map fun i => (d i).val).toArray
def tail (X : List Point) (i j : ℤ) : ℤ := flis ((X.filter fun z => i < z.2 && z.2 ≤ j).map Prod.snd)
/-- The profile that leaves. -/
def out (D : Array ℤ) (X : List Point) : Array ℤ := ((range B).map fun j =>
  ((range B).filter (· ≤ j)).foldl (fun (m : ℤ) i => max m (D.getD (ix B i) 0 + tail X i j)) 0).toArray

/-- The interval on which `hi = lo + 1`; an empty one if they are equal; the number of errors. -/
def gap (lo hi : Array ℤ) (find : Finder) : Option Jump × ℕ :=
  let ch := (range B).filter fun j => lo.getD (ix B j) 0 ≠ hi.getD (ix B j) 0
  let ones := ch.all fun j => lo.getD (ix B j) 0 + 1 = hi.getD (ix B j) 0
  match ch.head?, ch.getLast? with
  | some a, some b =>
    let f := (find fun j => ⟨decide (a ≤ j), 0⟩).val
    (some ⟨a, if b = B + 1 then none else some (b + 1)⟩,
      (if ones && (b - a + 1 : ℤ) = ch.length then 0 else 1) + if f = some a then 0 else 1)
  | _, _ => (some ⟨0, some 0⟩, if (find fun _ => ⟨false, 0⟩).val.isNone then 0 else 1)

def stub (M R : ℕ) (l r : ℤ) : BlockOps Stub M R where
  build := fun _ d ps => ⟨⟨ps, table B d, 0, if ps.all (fun z => l < z.1 && z.1 ≤ r) then 0 else 1, 0, 0, 0⟩, 0⟩
  probe := fun _ _ _ => ⟨(⟨0, 0, 0⟩, none), 0⟩
  external := fun s find dhi dnew I =>
    let D' := table B dnew
    let up := decide (table B dhi = D')
    let lo := if up then s.D else D'
    let hi := if up then D' else s.D
    let ok := (range B).all fun i => hi.getD (ix B i) 0 = lo.getD (ix B i) 0 + bump (some I) i
    let g := gap B (out B lo s.X) (out B hi s.X) find
    let wrong := g.2 + (if ok && table B dhi = hi then 0 else 1) + (if Jump.real I then 0 else 1)
    let stop := if g.1.any Jump.real then 0 else 1
    ⟨({ s with D := D', bad := s.bad + wrong, calls := s.calls + 1, stopped := s.stopped + stop }, g.1), 0⟩
  event := fun s find d z add =>
    let X' := if add then (s.X.filter (·.1 < z.1)) ++ z :: s.X.filter (z.1 < ·.1) else s.X.filter (· ≠ z)
    let g := if add then gap B (out B s.D s.X) (out B s.D X') find else gap B (out B s.D X') (out B s.D s.X) find
    let ok := table B d = s.D && l < z.1 && z.1 ≤ r && s.age + 2 ≤ T && (if add then s.X.all (·.1 ≠ z.1) else s.X.contains z)
    ⟨({ s with X := X', age := s.age + 2, bad := s.bad + g.2 + (if ok then 0 else 1), events := s.events + 1 }, g.1), 0⟩

/-- The mutants: 1, the clock is late; 2, empty intervals are passed on as if they were not. -/
def assignO {M R : ℕ} (O : Blocks Stub M R) (kind : ℕ) : Blocks Stub M R :=
  if kind = 2 then { O with
      event := fun n l r s f d z a => let e := O.event n l r s f d z a
        ⟨(e.val.1, e.val.2.map fun I => if Jump.real I then I else ⟨I.first, none⟩), 0⟩ }
  else O

def assignM {M R : ℕ} (O : Blocks Stub M R) (T kind : ℕ) (ω : Tape (Shared.Scale M) R) (g : Chain Stub) (op : Op) :
    Run (Chain Stub × ℕ) := assignS (assignO O kind) (if kind = 1 then T + 1 else T) ω g op

end

def tailsOk (N M : ℕ) (a : Arr) (B : ℕ) (g : Chain Stub) : Bool :=
  g.cells = a.toArray && g.tails.size = N / M + 2 && g.slots.size = N / M + 1 &&
  (List.range (N / M + 2)).all (fun k => (range B).all fun j => (rankS j (g.tails.getD k .nil)).val =
    flis (vals ((a.take (k * M)).map fun o => o.filter (· ≤ j)))) &&
  (List.range (N / M + 1)).all fun k => match g.slots.getD k none with
    | none => false
    | some s => s.st.X = (points a).filter (fun z => ((k * M : ℕ) : ℤ) ≤ z.1 && z.1 < (((k + 1) * M : ℕ) : ℤ)) && s.st.age = 2 * s.used

def test (runs steps kind : ℕ) : String × Array ℕ := Id.run do
  let mut s := 12345; let mut c := Array.replicate 9 0
  for _ in [0:runs] do
    s := next s; let T := 5 + rnd s 6; s := next s; let M := T + rnd s 3; s := next s; let N := rnd s 30; s := next s; let B := 1 + rnd s 5
    let mut a : Arr := []
    for _ in [0:N] do s := next s; a := (if rnd s 5 = 0 then none else some ((rnd (next s) (2 * B + 1) : ℕ) - (B : ℤ))) :: a
    let O : Blocks Stub M 0 := Blocks.of fun _ l r => stub T B M 0 l r
    let mut g := (startS O B (fun _ _ => 0) a).val
    c := c.modify 0 (· + 1)
    if !tailsOk N M a B g then c := c.modify 7 (· + 1)
    for _ in [0:steps] do
      s := next s; let x := rnd s (N + 2); s := next s; let y : ℤ := (rnd s (2 * B + 1) : ℕ) - (B : ℤ)
      a := assign a x y
      let old := g.slots
      let gOld := g
      let r := assignM O T kind (fun _ _ => 0) g (x, y)
      g := r.val.1
      c := c.modify 1 (· + 1)
      if !tailsOk N M a B g || r.val.2 ≠ flis (vals a) then c := c.modify 7 (· + 1)
      -- the blocks before one of them is built again: `renewS` drops what the old one has counted
      let mid := if x < N then (do let h ← leaveS (assignO O kind) gOld x; eventS (assignO O kind) h true x y).val else gOld
      let mut built := false
      for k in [0:N / M + 1] do
        match old.getD k none, mid.slots.getD k none, g.slots.getD k none with
        | some u, some v, some w =>
          if x < N && k = x / M && w.used = 0 then built := true
          c := c.modify 3 (· + (v.st.events - u.st.events)); c := c.modify 4 (· + (v.st.calls - u.st.calls))
          c := c.modify 5 (· + (v.st.stopped - u.st.stopped)); c := c.modify 6 (· + (v.st.bad - u.st.bad))
        | _, _, _ => c := c.modify 7 (· + 1)
      if built then c := c.modify 2 (· + 1) else c := c.modify 8 (max r.cost)
  return (s!"error {kind}: runs, assignments, builds, events, external, stopped, violated, wrong, steps = {c.toList}", c)

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  let c := test 60 20 0
  say c.1 (c.2.getD 6 1 + c.2.getD 7 1 == 0 && c.2.getD 2 0 > 300 && c.2.getD 3 0 > 1000 && c.2.getD 4 0 > 200 && c.2.getD 5 0 > 100)
  let c := test 60 20 1
  say s!"planted, a clock one event late: {c.1}" (c.2.getD 6 0 > 0)
  let c := test 60 20 2
  say s!"planted, empty intervals passed on: {c.1}" (c.2.getD 6 0 > 0 && c.2.getD 7 0 > 0)
  IO.println "CUBE CHAIN OK"

end DynLIS.CubeOuter.O7.Test
