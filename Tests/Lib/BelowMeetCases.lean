module

public import RangeLIS.BelowHalf.MeetDefs
public meta import RangeLIS.BelowHalf.MeetDefs

/-!
# Small cases for the tests of one maximum and of ties (used by `Tests/Lib/BelowLiveRuns.lean`)

All shapes with `m` rows and `n` arguments; all matrices with increasing differences whose rows start at `c ∈ {-1, 0, 1}` above the row
before and whose differences grow by 0 or 1 per argument (the weights are part of the rows: `b = 0`); all masks with the rectangle property.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet.Tests

abbrev Tab := Array Int

def rng (a b : Int) : List Int := (List.range (b - a).toNat).map fun (i : Nat) => a + (i : Int)

structure Case where
  m : Int
  n : Int
  adm : Tab
  M : Tab
  A : Array Bool

namespace Case
variable (c : Case)
def ad (z : Int) : Int := c.adm[z.toNat]!
def ix (z x : Int) : Nat := (z * c.n + x).toNat
def feas (z x : Int) : Bool := 0 ≤ z && z < c.m && c.ad z ≤ x && x < c.n
def lowM (z x : Int) : Int := c.M[c.ix z x]!
def inA (z x : Int) : Bool := c.feas z x && c.A[c.ix z x]!
def highM (z x : Int) : Int := c.lowM z x + if c.inA z x then 1 else 0
def rows := rng 0 c.m
def cols := rng 0 c.n
end Case

def topOf (c : Case) (M : Int → Int → Int) (x : Int) : Int :=
  ((c.rows.filter (c.feas · x)).map (M · x)).foldl max (-1000)

/-- Tables are arrays, not functions: a function built from a table is made anew at every call. -/
abbrev Tab.at (t : Tab) (x : Int) : Int := t[x.toNat]!

/-- Convex among `l`. -/
def convex (l : List Int) (p : Int → Bool) : Bool :=
  let h := l.filter p
  match h.head?, h.getLast? with
  | some a, some b => h.length == (b - a + 1).toNat
  | _, _ => true

def ends (l : List Int) (p : Int → Bool) : Int × Int :=
  let h := l.filter p
  (h.head?.getD 0, h.getLast?.getD (-1) + 1)

/-- A set of pairs as in the text; `corner = false`: the rectangle is asked for feasible pairs only. -/
def boxed (corner : Bool) (c : Case) : Bool :=
  c.rows.all fun s => c.cols.all fun j => !c.inA s j || (rng s c.m).all fun t => (rng j c.n).all fun k => !c.inA t k ||
    (rng s (t + 1)).all fun z => (rng j (k + 1)).all fun x => c.inA z x || (!corner && !c.feas z x)

def rising (c : Case) (M : Int → Int → Int) : Bool :=
  (rng 0 (c.m - 1)).all fun s => (rng 0 (c.n - 1)).all fun j =>
    !c.feas (s + 1) j || M s (j + 1) + M (s + 1) j ≤ M s j + M (s + 1) (j + 1)

/-- All sequences of length `k` over `l`. -/
def seqs {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => (seqs l k).flatMap fun s => l.map (· :: s)

def adms (m n : Nat) : List Tab :=
  ((seqs (rng 0 n) (m - 1)).map (0 :: ·)).filterMap fun l =>
    if l.zip l.tail |>.all fun (a, b) => a ≤ b then some l.toArray else none

/-- Matrices: row by row. -/
def mats (m n : Nat) (adm : Tab) : List Tab := Id.run do
  let mut acc : List Tab := [(List.replicate n (0 : Int)).toArray]
  for z in [1:m] do
    let a := adm[z]!
    let k := n - 1 - a.toNat
    let mut nxt := []
    for old in acc do
      for c in [(-1 : Int), 0, 1] do
        for inc in seqs [(0 : Int), 1] k do
          let mut row : Tab := #[]
          let mut d := c
          let mut is := inc
          for x in [0:n] do
            if (x : Int) > a then
              d := d + is.head!
              is := is.tail!
            row := row.push (if (x : Int) < a then 777 else old[(z - 1) * n + x]! + d)
          nxt := (old ++ row) :: nxt
    acc := nxt
  return acc

structure State where
  M : Int → Int → Int
  gT : Tab
  pT : Tab
  qT : Tab
  hT : Tab

namespace State
variable (s : State)
def G (x : Int) : Int := s.gT.at x
def p (x : Int) : Int := s.pT.at x
def q (x : Int) : Int := s.qT.at x
def h (x : Int) : Int := s.hT.at x
end State

def stateOf (c : Case) (M : Int → Int → Int) : State × Bool := Id.run do
  let g : Tab := (c.cols.map (topOf c M)).toArray
  let h : Tab := (c.rows.map fun z => ((c.cols.filter (c.feas z)).map fun x => g.at x - M z x).foldl min 1000).toArray
  let sit := fun z x => c.feas z x && g.at x - M z x == h.at z
  let e := c.rows.map fun z => ends c.cols (sit z)
  let p : Tab := (e.map (·.1)).toArray
  let q : Tab := (e.map (·.2)).toArray
  return (⟨M, g, p, q, h⟩, (c.rows.all fun z => convex c.cols (sit z)) &&
    (rng 0 (c.m - 1)).all fun z => p.at z ≤ p.at (z + 1) && q.at z ≤ q.at (z + 1))

/-- All cases with increasing differences also after the event. -/
def forCases (m n : Nat) (corner : Bool) (f : Case → IO Unit) : IO Unit := do
  for adm in adms m n do
    let c0 : Case := ⟨m, n, adm, (List.replicate (m * n) 0).toArray, #[]⟩
    let masks := (seqs [false, true] (m * n)).filterMap fun l =>
      let c := { c0 with A := l.toArray }
      if (c.rows.all fun z => c.cols.all fun x => c.feas z x || !l.toArray[c.ix z x]!) && boxed corner c then some l.toArray else none
    for M in mats m n adm do
      for A in masks do
        let c : Case := ⟨m, n, adm, M, A⟩
        if rising c c.highM then f c

/-- Run named checks on all cases; print the first failure of each and the counts. -/
def runAll (m n : Nat) (corner : Bool) (checks : Case → List (String × Bool)) : IO Unit := do
  let tot ← IO.mkRef 0
  let hits ← IO.mkRef 0
  let names ← IO.mkRef ([] : List (String × Nat))
  forCases m n corner fun c => do
    tot.modify (· + 1)
    if c.A.any id then hits.modify (· + 1)
    for (s, b) in checks c do
      if !b then
        match (← names.get).lookup s with
        | none => names.modify ((s, 1) :: ·); IO.println s!"first failure of {s}: adm {c.adm} M {c.M} A {c.A}"
        | some k => names.modify fun l => (s, k + 1) :: l.filter (·.1 != s)
  IO.println s!"{m} rows {n} arguments: {← tot.get} cases, {← hits.get} with a gain; failures {← names.get}"

end RangeLIS.BelowHalf.Meet.Tests
