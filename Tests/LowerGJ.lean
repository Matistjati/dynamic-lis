module

public import RangeLIS.Lower.GJ
public import Tests.Lib.LowerUtil
public meta import RangeLIS.Lower.GJ
public meta import Tests.Lib.LowerUtil

@[expose] public section

open RangeLIS RangeLIS.Lower Smoke.Lower

/-- counters of one instance:
`(queries, formula failures, max=0, max=1, max=2, instances with a duplicate value,
  gjArr ≠ gjArrRef, endpoint mismatches, toggle failures, length failures)` -/
structure Ctr where
  q : ℕ := 0
  bad : ℕ := 0
  m0 : ℕ := 0
  m1 : ℕ := 0
  m2 : ℕ := 0
  dup : ℕ := 0
  ref : ℕ := 0
  ends : ℕ := 0
  tog : ℕ := 0
  len : ℕ := 0
  deriving Repr

def Ctr.add (a b : Ctr) : Ctr :=
  ⟨a.q + b.q, a.bad + b.bad, a.m0 + b.m0, a.m1 + b.m1, a.m2 + b.m2, a.dup + b.dup,
   a.ref + b.ref, a.ends + b.ends, a.tog + b.tog, a.len + b.len⟩

/-- Check one instance. `spec = true` uses the spec's `rangeLis` (brute force), otherwise
patience sorting. `W` is the reference construction's `gjWRef`. -/
def gjCase (spec : Bool) (R C : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) : Ctr := Id.run do
  let W := gjWRef R C A
  let a := gjArr R C W A v
  let n := gjN R C
  let mut c : Ctr := {}
  if a != gjArrRef R C W A v then c := { c with ref := c.ref + 1 }
  -- a second width: the smallest the theorem allows
  if gjArr R C (3 * C + 1) A v != gjArrRef R C (3 * C + 1) A v then c := { c with ref := c.ref + 1 }
  if (vals a).dedup.length < (vals a).length then c := { c with dup := 1 }
  if 2 * a.length != 4 * C + 4 * R + 9 * (R * (C * (C + 1))) + 2 * ones R C A then
    c := { c with len := c.len + 1 }
  for j in List.range C do
    let l := gjQL R C W A j
    let r := gjQR R C W A j
    let ans := if spec then rangeLis a l r else rangeLisP a l r
    let m := maxPlus R (A j) v
    c := { c with q := c.q + 1, bad := c.bad + (if ans = gjK R C j + m then 0 else 1),
                  m0 := c.m0 + (if m = 0 then 1 else 0), m1 := c.m1 + (if m = 1 then 1 else 0),
                  m2 := c.m2 + (if m = 2 then 1 else 0) }
    -- the ends are the cells of a_j and a'_j (a'_j closes right column C-1-j)
    if get a l != some ((gjYa n j * W : ℕ) : ℤ) ||
       get a r != some ((gjYa' n (C - 1 - j) * W : ℕ) : ℤ) then
      c := { c with ends := c.ends + 1 }
  for i in List.range R do
    for b in [false, true] do
      if gjArr R C W A (Function.update v i b) !=
          a.set (gjBPos R C W A i) (some (gjBVal R C W i b)) then
        c := { c with tog := c.tog + 1 }
  return c

def gjSweep (spec : Bool) (R C : ℕ) : Ctr :=
  (List.range (2 ^ (R * C + R))).foldl
    (fun c code => c.add (gjCase spec R C (matOf R code) (vecOf (code / 2 ^ (R * C))))) {}

def gjRandom (R C trials seed : ℕ) : Ctr :=
  (List.range trials).foldl (fun c t =>
    let s := lcg (seed + 31 * t)
    c.add (gjCase false R C (matOf R (s / 4096)) (vecOf (lcg s / 4096)))) {}

-- the spec itself (brute force over sublists), every instance of 1×1 (arrays of 13 or 14 cells)
#eval s!"GJ spec  R=1 C=1: {repr (gjSweep true 1 1)}"
-- patience sorting, exhaustive over A and v
#eval s!"GJ exh   R=2 C=1: {repr (gjSweep false 2 1)}"
#eval s!"GJ exh   R=1 C=2: {repr (gjSweep false 1 2)}"
#eval s!"GJ exh   R=2 C=2: {repr (gjSweep false 2 2)}"
#eval s!"GJ exh   R=3 C=2: {repr (gjSweep false 3 2)}"
#eval s!"GJ exh   R=2 C=3: {repr (gjSweep false 2 3)}"
#eval s!"GJ exh   R=1 C=4: {repr (gjSweep false 1 4)}"
#eval s!"GJ exh   R=4 C=1: {repr (gjSweep false 4 1)}"
#eval s!"GJ rand  R=4 C=4: {repr (gjRandom 4 4 12 1)}"
#eval s!"GJ rand  R=6 C=3: {repr (gjRandom 6 3 12 2)}"
#eval s!"GJ rand  R=3 C=6: {repr (gjRandom 3 6 8 3)}"

/-! ### Mutants (each must fail) -/

/-- failures of the formula with constant `k` in place of `gjK`'s `+ 3` -/
def mutConst (R C : ℕ) (off : ℕ) : ℕ :=
  ((List.range (2 ^ (R * C + R))).map fun code =>
    let A := matOf R code
    let v := vecOf (code / 2 ^ (R * C))
    let W := gjWRef R C A
    ((List.range C).filter fun j =>
      rangeLisP (gjArr R C W A v) (gjQL R C W A j) (gjQR R C W A j) !=
        gjK R C j - 3 + off + maxPlus R (A j) v).length).sum

/-- left column, centre and right column with factor `f` in place of the factor 3 of the weights -/
def leftColF (f R C W : ℕ) (A : ℕ → ℕ → Bool) (j : ℕ) : List ℤ :=
  let n := gjN R C
  run W (gjYa n j) 1 ++
  (List.range R).flatMap (fun i => run W (gjYl n i j) (f * (C - j))) ++
  (List.range R).reverse.flatMap (fun i => run W (gjYt n i j) (f * (C - j) + (A j i).toNat))

def rightColF (f R C W : ℕ) (j : ℕ) : List ℤ :=
  let n := gjN R C
  (List.range R).flatMap (fun i => run W (gjYr n i j) (f * (j + 1))) ++ run W (gjYa' n j) 1

/-- the answers of query `j` on the factor-`f` array, minus `max_i (A[j][i] + v_i)`, over
all `v`: the formula has the form "constant + max" iff this list is constant -/
def residuesF (f R C : ℕ) (A : ℕ → ℕ → Bool) (j : ℕ) : List ℤ :=
  let W := 3 * C + 3
  let left := (List.range C).flatMap (leftColF f R C W A)
  let lo := ((List.range j).flatMap (leftColF f R C W A)).length
  let hi := left.length + 2 * R + ((List.range (C - j)).flatMap (rightColF f R C W)).length - 1
  (List.range (2 ^ R)).map fun vc =>
    let vals := left ++ gjMid R C W (vecOf vc) ++ (List.range C).flatMap (rightColF f R C W)
    (rangeLisP (vals.map some) lo hi : ℤ) - maxPlus R (A j) (vecOf vc)

/-- number of `(A, j)` for which the factor-`f` array is not "constant + max" -/
def mutFactor (f R C : ℕ) : ℕ :=
  ((List.range (2 ^ (R * C))).map fun code =>
    ((List.range C).filter fun j => (residuesF f R C (matOf R code) j).dedup.length != 1).length).sum

#eval s!"GJ mutant constant +2 (GJ21's own, for b_i of weight v_i), R=2 C=2: failures {mutConst 2 2 2} of {2 ^ 6 * 2} (must be > 0)"
#eval s!"GJ control constant +3, R=2 C=2: failures {mutConst 2 2 3} (must be 0)"
#eval s!"GJ control factor 3, R=3 C=2: (A,j) not of the form const+max: {mutFactor 3 3 2} of {2 ^ 6 * 2} (must be 0)"
#eval s!"GJ mutant factor 1 instead of 3, R=3 C=2: (A,j) not of the form const+max: {mutFactor 1 3 2} of {2 ^ 6 * 2} (must be > 0)"
-- informative, not a mutant: with factor 2 the small cases still have the form const+max
#eval s!"GJ factor 2, R=3 C=2: {mutFactor 2 3 2}; R=3 C=3: {mutFactor 2 3 3} of {2 ^ 9 * 3}"

-- R = 0 (outside the theorem, which assumes 0 < R): the array is a_j's and a'_j's only,
-- every query answers 2, and the formula's right side in ℕ is 3(C−j)(C−j+1) + 3.
#eval (rangeLis (gjArr 0 2 9 (matOf 0 0) (vecOf 0)) (gjQL 0 2 9 (matOf 0 0) 0) (gjQR 0 2 9 (matOf 0 0) 0),
       gjK 0 2 0 + maxPlus 0 (matOf 0 0 0) (vecOf 0))
