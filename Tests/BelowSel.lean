module

public import RangeLIS.BelowHalf.SelContracts
public meta import RangeLIS.BelowHalf.SelContracts

/-!
# Tests of the shared cold selector against brute force

Random families with all hypotheses of `SelGood`, small axes with any origin, ends of domains also outside of the frame, ties, runs. A reader that is asked for an
entry that does not exist returns a huge number, so that its use is seen. All names, arguments (also too small ones) and intervals of sites.

1. **The selector**: value, first and last best site, for `best` and `read`; steps; the number of stored switches against `runs - 1 + depth · Σ o`.
2. **One name** (`Seed`): all functions of `ColdGood`.
3. **Wrong variants**, each of which must be noticed: 1 a node keeps only its first switch; 2 the names of a node are those with its *last* site; 3 a part of a
   run is read at the end of the run; 4 all sites are one run; 5 weights that decrease inside a run (a hypothesis of `Runs` fails); 6 `least` tries only the
   first argument, 7 only the argument before; 8 the place that `least` finds as witness; 9 a switch for every argument (seen by the count only);
   10 `least` gives `(0, 0)` if there is no first argument, 11 if there is none before it. (10 and 11 together were an error of the first version: a
   `return` inside `← if … else` left the whole block. The test of one name failed at its third family. Now each case is counted.)
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf.Sel RangeLIS.Steps
open DynLIS.CubeBlock.K3 (first last)
open DynLIS.CubeOuter (lg)

namespace SelTests

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096
def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg
def range (l h : ℤ) : List ℤ := (List.range (h + 1 - l).toNat).map fun i => l + (i : ℕ)

/-- Some number of steps. -/
def pay : ℕ → Steps Unit
  | 0 => return ()
  | k + 1 => do tick; pay k

/-! ### Instances -/

structure Inst where
  B : Frame
  x0 : ℤ
  F : Array (Array ℤ)
  M : Array (Array ℤ)
  lo : Array ℤ
  ad : Array ℤ
  es : List ℤ

namespace Inst
variable (I : Inst)
def f (i z : ℤ) : ℤ := (I.F.getD (i - I.B.n0).toNat #[]).getD (z - I.B.s0).toNat 0
def m (z x : ℤ) : ℤ := (I.M.getD (z - I.B.s0).toNat #[]).getD (x - I.x0).toNat 0
def low (i : ℤ) : ℤ := I.lo.getD (i - I.B.n0).toNat 0
def adm (z : ℤ) : ℤ := I.ad.getD (z - I.B.s0).toNat 0
def okF (i z : ℤ) : Bool := I.B.n0 ≤ i ∧ i ≤ I.B.n1 ∧ I.B.s0 ≤ z ∧ z ≤ I.B.s1 ∧ I.low i ≤ z
def okM (z x : ℤ) : Bool := I.B.s0 ≤ z ∧ z ≤ I.B.s1 ∧ I.adm z ≤ x ∧ x ≤ I.B.x1
def src (κ : ℕ) : Src where
  F i z := do pay κ; return if I.okF i z then I.f i z else 1000000 + 1000 * z
  low i := do pay κ; return if I.B.n0 ≤ i ∧ i ≤ I.B.n1 then I.low i else 1000000
  M z x := do pay κ; return if I.okM z x then I.m z x else 3000000 - 777 * x
  adm z := do pay κ; return if I.B.s0 ≤ z ∧ z ≤ I.B.s1 then I.adm z else 1000000
def size : ℕ := (max (max (I.B.n1 - I.B.n0) (I.B.s1 - I.B.s0)) (I.B.x1 - I.x0)).toNat
/-- `Σ o`, with `o` the oscillation itself. -/
def osc : ℕ := ((range I.B.s0 (I.B.s1 - 1)).map fun z => if I.adm (z + 1) ≤ I.B.x1 then
  ((I.m z (I.adm (z + 1)) - I.m (z + 1) (I.adm (z + 1))) - (I.m z I.B.x1 - I.m (z + 1) I.B.x1)).toNat else 0).sum
/-- The answer by brute force. -/
def truth (i x a b : ℤ) : Option (ℤ × ℤ × ℤ) :=
  let zs := (range a b).filter fun z => I.okF i z && I.okM z x
  let v := (zs.map fun z => I.f i z + I.m z x).foldl max (-1000000)
  match zs.filter fun z => I.f i z + I.m z x = v with
  | [] => none
  | z :: r => some (v, z, (z :: r).getLast (by simp))
end Inst

/-- Random sorted numbers in `a … b`. -/
def sorted (s k : ℕ) (a b : ℤ) : Array ℤ := ((List.range k).map fun j => a + (rnd (s + 7 * j) % (b + 1 - a).toNat : ℕ)).mergeSort.toArray

/-- `falling`: weights may decrease inside a run. `big`: how large the differences are. -/
def gen (s N Z X big : ℕ) (falling : Bool := false) : Inst := Id.run do
  let r := fun k => rnd (s * 1000003 + k)
  let n0 : ℤ := (r 1 % 5 : ℕ) - 2; let s0 : ℤ := (r 2 % 9 : ℕ) - 5; let x0 : ℤ := (r 3 % 7 : ℕ) - 3
  let B : Frame := ⟨n0, n0 + N - 1, s0, s0 + Z - 1, x0 + X - 1⟩
  let edge := (Array.range Z).map fun z => z ≠ 0 && r (100 + z) % 3 ≠ 0
  let mut F := #[]; let mut acc : Array ℤ := Array.replicate Z 0
  let mut c : Array ℤ := #[0]
  for z in [1:Z] do
    let up : ℤ := if edge.getD z true || falling then (r (200 + z) % 5 : ℕ) - 3 else if r (250 + z) % 2 == 0 then (r (200 + z) % 3 : ℕ) else 0
    c := c.push (c.getD (z - 1) 0 + up)
  for i in [0:N] do
    let mut run : ℤ := 0; let mut row := #[]
    for z in [0:Z] do
      run := run + (if r (1000 + 40 * i + z) % 4 == 0 then r (3000 + 40 * i + z) % (big + 1) else 0 : ℕ)
      acc := acc.set! z (acc.getD z 0 + run); row := row.push (acc.getD z 0 + c.getD z 0 + (r (300 + i) % 4 : ℕ))
    F := F.push row
  let ad := (sorted (s * 77 + 5) Z x0 (if s % 2 = 0 then x0 + X / 3 else x0 + X)).set! 0 x0
  let mut M : Array (Array ℤ) := #[]; let mut mc : Array ℤ := Array.replicate X 0
  for z in [0:Z] do
    if z = 0 || edge.getD z true then
      let mut run : ℤ := (r (400 + z) % 7 : ℕ) - 3 - (big : ℤ) * (r (450 + z) % 2 : ℕ)
      for x in [0:X] do
        run := run + (if r (5000 + 40 * z + x) % 2 == 0 then r (7000 + 40 * z + x) % (big + 1) else 0 : ℕ)
        mc := mc.set! x (mc.getD x 0 + run)
    M := M.push mc
  return ⟨B, x0, F, M, sorted (s * 91 + 3) N (s0 - 1) (s0 + Z + 1), ad, (range (s0 + 1) (s0 + Z - 1)).filter fun z => edge.getD (z - s0).toNat true⟩

/-! ### Wrong variants -/

def partX (bug : ℕ) (S : Src) (i x a b : ℤ) : Tree → Steps ℤ
  | .one _ r => Tree.bid S i x (if bug = 3 then r else min b r)
  | .two l r sw p q => do
    if a ≤ l ∧ r ≤ b then Tree.full S i x (.two l r sw p q)
    else if b ≤ p.hi then partX bug S i x a b p
    else if p.hi < a then partX bug S i x a b q
    else return max (← partX bug S i x a b p) (← partX bug S i x a b q)

def joinX (bug : ℕ) (S : Src) (B : Frame) (p q : Tree) : Steps Tree := do
  let c ← last B.n0 B.n1 fun i => do return decide ((← S.low i) ≤ if bug = 2 then q.hi else p.lo)
  let x ← S.adm q.hi
  let rs ← RangeLIS.BelowHalf.Store.runs (Tree.drop S p.lo q.hi) B.x1 x
  let rs := if bug = 1 then rs.take 1 else if bug = 9 then (range x B.x1).map fun y => (y, y, 0) else rs
  let sw ← traverseL (fun r : ℤ × ℤ × ℤ => do return (r.1, ← first B.n0 c fun i => do return decide ((← p.full S i r.1) ≤ (← q.full S i r.1)))) rs
  return .two p.lo q.hi (← toArrayL sw) p q

def makeX (bug : ℕ) (S : Src) (B : Frame) (R : Array ℤ) : ℕ → ℕ → ℕ → Steps Tree
  | d + 1, a, b => do if a < b then joinX bug S B (← makeX bug S B R d a ((a + b) / 2)) (← makeX bug S B R d ((a + b) / 2 + 1) b)
                      else return .one (R.getD a 0) (R.getD (b + 1) 0 - 1)
  | 0, _, _ => return .one 0 0

def buildX (bug : ℕ) (S : Src) (B : Frame) (es : List ℤ) : Steps Tree :=
  if bug = 0 then Tree.build S B es else let R := (B.s0 :: ((if bug = 4 then [] else es) ++ [B.s1 + 1])).toArray; makeX bug S B R 99 0 (R.size - 2)

def readX (bug : ℕ) (S : Src) (B : Frame) (T : Tree) (i x a b : ℤ) : Steps (Option (ℤ × ℤ × ℤ)) :=
  if bug ≠ 3 then T.read S B i x a b else do
    let c ← Tree.clip S B i x a b
    if c.2 < c.1 then return none
    let v ← partX 3 S i x c.1 c.2 T
    return some (v, ← first c.1 c.2 fun z => do return decide (v ≤ (← partX 3 S i x c.1 z T)), ← last c.1 c.2 fun z => do return decide (v ≤ (← partX 3 S i x z c.2 T)))

def switches : Tree → ℕ
  | .one _ _ => 0
  | .two _ _ sw p q => sw.size + switches p + switches q

def depth : Tree → ℕ
  | .one _ _ => 0
  | .two _ _ _ p q => max (depth p) (depth q) + 1

/-- Steps of one question, as the proof bounds them: `d` is the depth, `L` the logarithm. -/
def readBound (L d κ : ℕ) : ℕ := (κ + L * (κ + 1) + 1) + (4 * d + 1) * ((d + 1) * (L + 2) + 2 * κ + 1) * (2 * L + 1) + 2 * L + 2

/-- Are all answers right? Are the steps of the questions in the bound? Is the number of switches? -/
def check (bug κ : ℕ) (I : Inst) : Bool × Bool × Bool × ℕ := Id.run do
  let S := I.src κ
  let T := (buildX bug S I.B I.es).val
  let mut ok := true; let mut cheap := true; let mut asked := 0
  for i in range I.B.n0 I.B.n1 do
    for x in range (I.x0 - 1) I.B.x1 do
      for a in range (I.B.s0 - 1) I.B.s1 do
        for b in range (a - 1) (I.B.s1 + 1) do
          let r := readX bug S I.B T i x a b
          let t := I.truth i x a b
          asked := asked + 1
          ok := ok && r.val == t && (bug == 3 || (T.best S I.B i x a b).val == t.map Prod.fst)
          cheap := cheap && r.cost ≤ readBound (lg I.size) (depth T) κ
  return (ok, cheap, switches T ≤ I.es.length + depth T * I.osc, asked)

#eval show IO Unit from do
  let mut asked := 0; let mut sws := 0; let mut more := 0; let mut cases := 0
  for s in [1:260] do
    let I := gen s (1 + s % 6) (1 + s % 9) (1 + s % 7) (s % 4)
    let r := check 0 (s % 3) I
    need r.1 s!"selector {s}"; need r.2.1 s!"steps {s}"; need r.2.2.1 s!"switches {s}"
    let T := (Tree.build (I.src 0) I.B I.es).val
    cases := cases + 1; asked := asked + r.2.2.2; sws := sws + switches T; if I.es.length < switches T then more := more + 1
  IO.println s!"selector: {cases} families, {asked} questions, {sws} switches, {more} families with a node that switches twice"
  need (40 ≤ more) "few switches"
  for bug in [1, 2, 3, 4, 5, 9] do
    let mut seen := 0
    for s in [1:120] do
      let I := gen s (1 + s % 6) (3 + s % 7) (2 + s % 6) (1 + s % 3) (bug == 5)
      let r := check (if bug = 5 then 0 else bug) 0 I
      if bug = 9 then need r.1 "variant 9 has right answers"
      if (if bug = 9 then !r.2.2.1 else !r.1) then seen := seen + 1
    IO.println s!"wrong variant {bug}: noticed in {seen} of 119 families"
    need (5 ≤ seen) "wrong variant not noticed"

/-! ### Installation: steps -/

/-- For each switch: two full readings for each test of a name, and the search for the next argument. -/
def joinBound (L κ : ℕ) : ℕ := L * (2 * ((L + 1) * (L + 2) + 2 * κ + 1) + 1) + 2 * L * (2 * κ + 1) + 4 * κ + 12

#eval show IO Unit from do
  for s in [1:40] do
    let κ := s % 3
    let I := gen s (5 + s) (10 + 3 * s) (8 + 2 * s) (1 + s % 3)
    let T := Tree.build (I.src κ) I.B I.es
    let bound := joinBound (lg I.size) κ * (1 + I.es.length + depth T.val * I.osc)
    need (T.cost ≤ bound) s!"installation {s}: {T.cost} > {bound}"
    if s % 13 = 0 then IO.println s!"installation: size {I.size}, runs {I.es.length + 1}, oscillation {I.osc}, switches {switches T.val}, steps {T.cost}, bound {bound}"

/-! ### One name -/

/-- The first argument of the site `l`, and the first one from there on whose first best site is not before `l`. -/
def probe (s : Seed) (S : Src) (B : Frame) (T : Tree) (l : ℤ) : ℤ × ℤ :=
  let a := (S.adm l).val
  (a, (first a B.x1 fun x => do return decide (l ≤ (← s.ext S B T x).2.1)).val)

/-- `bug` 6, 7: only one of the two arguments; 8: the witness is the place that `least` finds; 10, 11: `(0, 0)` in one of the two cases with one argument. -/
def leastX (bug : ℕ) (s : Seed) (S : Src) (B : Frame) (T : Tree) (l h : ℤ) : ℤ × ℤ :=
  let (a, m) := probe s S B T l
  if bug = 10 ∧ B.x1 < m ∨ bug = 11 ∧ m ≤ a then (0, 0)
  else if bug ≠ 6 ∧ bug ≠ 7 then (s.least S B T l h).val else
    let y := if bug = 6 then min m B.x1 else max a (m - 1)
    ((s.bracket S B T l h y).val, y)

/-- Right? Rows; and how often `least` had no first argument, none before it, and both. -/
def cold (bug : ℕ) (I : Inst) : Bool × ℕ × ℕ × ℕ × ℕ := Id.run do
  let S := I.src 0
  let T := (Tree.build S I.B I.es).val
  let mut ok := true; let mut rows := 0; let mut late := 0; let mut early := 0; let mut two := 0
  for i in range I.B.n0 I.B.n1 do
    let zs := (range I.B.s0 I.B.s1).filter fun z => I.okF i z && I.adm z ≤ I.B.x1
    match (Seed.make S I.B i 5).val, zs with
    | none, [] => continue
    | some s, z :: _ => do
      ok := ok && zs == range s.lo s.hi && z == s.lo
      let G := fun x => ((I.truth i x I.B.s0 I.B.s1).getD (0, 0, 0)).1 - 5
      let xs := fun z => range (I.adm z) I.B.x1
      let h := fun z => ((xs z).map fun x => G x - I.m z x).foldl min 1000000
      let g := fun z => h z - (I.f i z - 5)
      for x in xs s.lo do ok := ok && (s.top S I.B T x).val == G x && ((s.ext S I.B T x).val.2 == ((I.truth i x I.B.s0 I.B.s1).getD (0, 0, 0)).2)
      for z in zs do
        rows := rows + 1
        let u := if bug = 8 then (s.least S I.B T z z).val.2 else (s.wit S I.B T z).val
        ok := ok && (s.weight S z).val == I.f i z - 5 && some u == (xs z).find? fun x => G x - I.m z x == h z
        let (a, m) := probe s S I.B T z
        if I.B.x1 < m then late := late + 1 else if m ≤ a then early := early + 1 else two := two + 1
        for w in range z s.hi do ok := ok && (leastX bug s S I.B T z w).1 == ((range z w).map g).foldl min 1000000
    | _, _ => ok := false
  return (ok, rows, late, early, two)

#eval show IO Unit from do
  let mut rows := 0; let mut late := 0; let mut early := 0; let mut two := 0
  for s in [1:200] do
    let r := cold 0 (gen s (1 + s % 5) (1 + s % 8) (1 + s % 7) (s % 4))
    need r.1 s!"cold {s}"; rows := rows + r.2.1; late := late + r.2.2.1; early := early + r.2.2.2.1; two := two + r.2.2.2.2
  IO.println s!"one name: 199 families, {rows} rows; no first argument {late}, none before it {early}, both {two}"
  need (100 ≤ late ∧ 100 ≤ early ∧ 40 ≤ two) "a case of `least` is not reached"
  for bug in [6, 7, 8, 10, 11] do
    let mut seen := 0
    for s in [1:120] do if !(cold bug (gen s (1 + s % 5) (3 + s % 6) (3 + s % 5) (1 + s % 3))).1 then seen := seen + 1
    IO.println s!"wrong variant {bug}: noticed in {seen} of 119 families"
    need (5 ≤ seen) "wrong variant not noticed"

#eval IO.println "BELOW Sel OK"

end SelTests
