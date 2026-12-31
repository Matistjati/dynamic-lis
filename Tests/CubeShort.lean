module

public import RangeLIS.CubeOuter.ShortDefs
public import RangeLIS.CubeOuter.TreeDefs
public meta import RangeLIS.CubeOuter.ShortDefs
public meta import RangeLIS.CubeOuter.TreeDefs

/-!
# One short window against brute force

Run: `lake build Tests.CubeShort`, 50 s. The short transfer is a stand-in that computes scores and bands from the definitions; the row trees
are those of `Tree*.lean`. Each trial has up to 9 points with values in `0 … 8` (equal values occur), a random profile and a window with finite or
infinite ends, and then 10 operations: the profile moves up or down on an interval, or a point appears (after `admit`) or disappears. After every
operation all columns of the window are probed, in the new state and in the old one, and the answer is compared with the definition of `Ends`. The
bands are checked against `IsBands` too.

Planted errors: 1: only the first mark of a shift; 2: no `admit` before a point appears; 3: the old tree stays as it is after an event; 4: the
threshold `j` is not a candidate.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O4.Test

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

def LO : ℤ := -3
def HI : ℤ := 11
def L : ℤ := 0
def R : ℤ := 9
def rng (a b : ℤ) : List ℤ := (List.range (b + 1 - a).toNat).map fun (i : ℕ) => a + (i : ℤ)
def low (w : Win) : ℤ := w.a.getD LO
def high (w : Win) : ℤ := w.b.getD HI

def ins (z : Point) (X : Grid) : Grid := X.filter (fun p => decide (p.1 < z.1)) ++ z :: X.filter (fun p => decide (z.1 < p.1))

/-- The thresholds that gain at column `j`. -/
def gain (w : Win) (lo hi : Grid) (j : ℤ) : List ℤ := (rng (low w) j).filter fun i => decide (score hi (L, i) (R, j) ≠ score lo (L, i) (R, j))

def bandsOf (w : Win) (lo hi : Grid) : List Band :=
  let one := (rng (low w) (high w)).filterMap fun j =>
    let g := gain w lo hi j
    match g.head?, g.getLast? with
    | some a, some b => some (⟨j, if j = high w ∧ w.b = none then none else some j, if a = low w ∧ w.a = none then none else some a, b⟩ : Band)
    | _, _ => none
  one.foldr (fun b bs => match bs with
    | [] => [b]
    | b' :: rest => if b.r0 = b'.r0 ∧ b.r1 = b'.r1 ∧ b.c1 = some (b'.c0 - 1) then ⟨b.c0, b'.c1, b.r0, b.r1⟩ :: rest else b :: b' :: rest) []

def bandsOk (w : Win) (lo hi : Grid) (bs : List Band) : Bool :=
  (rng (low w) (high w)).all fun j => (rng (low w) j).all fun i =>
    (gain w lo hi j).contains i == bs.any fun b => decide (b.c0 ≤ j ∧ j ≤ b.c1.getD HI ∧ b.r0.getD LO ≤ i ∧ i ≤ b.r1)

def brute : ShortOps (Win × Grid) where
  build w pts := return (w, pts)
  read s i j := return score s.2 (L, i) (R, j)
  event s z add :=
    let X' := if add then ins z s.2 else s.2.erase z
    return (s, (s.1, X'), if add then bandsOf s.1 s.2 X' else bandsOf s.1 X' s.2)

def prof (s : List ℤ) (i : ℤ) : ℤ := ((s.filter fun t => decide (t ≤ i)).length : ℤ)
def rd (s : List ℤ) (i : ℤ) : Steps ℤ := return prof s i

abbrev St := ShortPart (Win × Grid) RowTree

structure Now where
  w : Win
  D : List ℤ
  X : Grid
  V : List ℤ

/-- `Ends`, by its definition. -/
def endsOk (c : Now) (j : ℤ) (f : Found) : Bool :=
  let en := fun i => prof c.D i + score c.X (L, i) (R, j)
  let is := rng (low c.w) j
  let top := (is.map en).foldl max 0
  let win := is.filter fun i => en i = top
  win.contains f.lo && win.contains f.hi && f.value == top && win.all fun i => decide (i ≤ f.hi) && c.V.all fun v => decide (i < v → f.lo < v)

/-- Probes, probes where the threshold `j` is not the only winner, wrong probes. -/
def check (c : Now) (s : St) (mt : ℕ) : ℕ × ℕ × ℕ :=
  (rng (low c.w) (high c.w)).foldl (fun a j =>
    let f := (probe brute treeOps (if mt = 4 then fun i => return (if i = j then -9 else prof c.D i) else rd c.D) s j).val
    (a.1 + 1, a.2.1 + (if f.lo < j then 1 else 0), a.2.2 + (if endsOk c j f then 0 else 1))) (0, 0, 0)

def plus (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def mix (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def hash (s k : ℕ) : ℕ := mix (mix s) / 2 ^ 20 % k

structure Out where
  probes : ℕ × ℕ × ℕ := (0, 0, 0)
  shifts : ℕ := 0
  events : ℕ := 0
  bands : ℕ := 0
  badBands : ℕ := 0
  /-- events with at least one mark that repair the old tree, and those that build it again -/
  mended : ℕ × ℕ := (0, 0)
  deriving Repr

def trial (seed mt : ℕ) (o : Out) : Out := Id.run do
  let h := fun a k => hash (seed * 1000 + a) k
  let mut o := o
  let X := (rng 1 9).filterMap fun x => if h x.toNat 4 = 0 then none else some (x, (h (x.toNat + 20) 9 : ℤ))
  let D := (rng (-1) 9).filter fun y => h (y.toNat + 40 + if y < 0 then 15 else 0) 2 = 0
  let u := h 60 4
  let w : Win := ⟨if u % 2 = 0 then none else some 2, if u / 2 = 0 then none else some 6, 0⟩
  let Z := X.filter fun z => decide (w.Holds z.2)
  let vals := (Z.map Prod.snd).mergeSort.dedup
  let mut c : Now := ⟨w, D, X, vals⟩
  let mut s : St := (build brute treeOps (rd D) w Z vals []).val
  o := { o with probes := plus o.probes (check c s mt) }
  for t in List.range 10 do
    let g := fun a k => h (100 + 20 * t + a) k
    if g 0 2 = 0 then
      -- the profile moves on `[y, next tail)` or `[y, ∞)`
      let y : ℤ := (g 1 11 : ℤ) - 1
      if !c.D.contains y then
        let nx := if g 2 3 = 0 then none else (c.D.filter fun t => decide (y < t)).head?
        let D' := y :: (match nx with | none => c.D | some t => c.D.erase t)
        let I : Jump := ⟨y, nx⟩
        let sh := fun (hi new : List ℤ) (s : St) => if mt = 1 then
            ({ s with t := (treeOps.repair (entryE brute (rd new) s.s) [s.base, s.newA] [y + 1] s.t).val,
                      n := (treeOps.repair (entryE brute (rd new) s.s) [s.base, s.newA] [y + 1] s.n).val } : St)
          else (shift brute treeOps (rd hi) (rd new) I s).val
        let s1 := sh D' D' s
        o := { o with shifts := o.shifts + 1, probes := plus o.probes (check { c with D := D' } s1 mt) }
        if g 3 2 = 0 then c := { c with D := D' }; s := s1
        else
          s := sh D' c.D s1
          o := { o with shifts := o.shifts + 1, probes := plus o.probes (check c s mt) }
    else
      let x : ℤ := (g 1 9 : ℤ) + 1
      let old := c.X.find? fun z => decide (z.1 = x)
      let z : Point := old.getD (x, (g 2 9 : ℤ))
      let add := old.isNone
      let X' := if add then ins z c.X else c.X.erase z
      if decide (w.Holds z.2) then
        if add && mt != 2 then
          s := (admit brute treeOps (rd c.D) z.2 s).val
        if add then c := { c with V := z.2 :: c.V }
        let e := (event brute treeOps (rd c.D) z add s).val
        let ok := if add then bandsOk w c.X X' e.2.2 else bandsOk w X' c.X e.2.2
        let marks := (bandMarks e.2.2).val.length
        let o1 := if marks = 0 then o.mended else if marks ≤ s.base.size then (o.mended.1 + 1, o.mended.2) else (o.mended.1, o.mended.2 + 1)
        o := { o with mended := o1 }
        o := { o with events := o.events + 1, bands := o.bands + e.2.2.length, badBands := o.badBands + (if ok then 0 else 1) }
        o := { o with probes := plus o.probes (check c e.1 mt) }
        s := if mt = 3 then { e.2.1 with t := s.t } else e.2.1
      c := { c with X := X' }
      o := { o with probes := plus o.probes (check c s mt) }
  return o

def run (mt : ℕ) : Out := (List.range 60).foldl (fun o s => trial (s + 1) mt o) {}

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  let c := run 0
  say s!"{(repr c).pretty (width := 1000)}"
    (c.probes.2.2 + c.badBands == 0 && c.probes.2.1 > 5000 && c.shifts > 200 && c.events > 200 && c.bands > 150)
  for (k, name) in [(1, "only the first mark of a shift"), (2, "no `admit`"), (3, "the tree stays old"), (4, "the threshold is no candidate")] do
    let b := (run k).probes.2.2
    say s!"planted, {name}: {b} errors" (b > 0)
  IO.println "CUBE SHORT OK"

end DynLIS.CubeOuter.O4.Test
