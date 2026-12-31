module

public import RangeLIS.Lower.BandA
public import Tests.Lib.LowerUtil
public meta import RangeLIS.Lower.BandA
public meta import Tests.Lib.LowerUtil

@[expose] public section

open RangeLIS RangeLIS.Lower Smoke.Lower

/-- A split chosen by `sc`: where `N_m(i) = 1` the reference construction puts the unit left; bit
`m·R+i` of `sc` moves it to the right. `sc = 0` is the reference construction's split. -/
def splitL (R C : ℕ) (M : ℕ → ℕ → Bool) (sc : ℕ) (m i : ℕ) : Bool :=
  bandLb C M m i && !(bit sc (m * R + i) && (M m i == bandM C M (m + 1) i))
def splitR (R C : ℕ) (M : ℕ → ℕ → Bool) (sc : ℕ) (m i : ℕ) : Bool :=
  bandRb C M m i || (bit sc (m * R + i) && (M m i == bandM C M (m + 1) i))

def isSplit (R C : ℕ) (M Lb Rb : ℕ → ℕ → Bool) : Bool :=
  (List.range C).all fun m => (List.range R).all fun i =>
    (Lb m i).toNat + (Rb m i).toNat + (bandM C M (m + 1) i).toNat == 1 + (M m i).toNat

def bandValsScript (R C : ℕ) (Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) : List ℤ :=
  let w := fun i m => 3 * (i + 1) + (Lb m i).toNat
  let wr := fun i m => 3 * (R - i) + (Rb m i).toNat
  -- slots in value order: (kind, i, m, size); kind 0 = left, 1 = centre, 2 = right
  let slots : List (ℕ × ℕ × ℕ × ℕ) :=
    ((List.range R).flatMap fun i =>
      (if i = 0 then [] else (List.range C).reverse.map fun m => (2, i - 1, m, wr (i - 1) m)) ++
      ((List.range C).map fun m => (0, i, m, w i m)) ++ [(1, i, 0, 2)]) ++
    ((List.range C).reverse.map fun m => (2, R - 1, m, wr (R - 1) m))
  -- start value of each slot
  let starts := (slots.foldl (fun (acc : List ((ℕ × ℕ × ℕ) × ℕ) × ℕ) s =>
    (acc.1 ++ [((s.1, s.2.1, s.2.2.1), acc.2 + 1)], acc.2 + s.2.2.2)) ([], 0)).1
  let start := fun k => ((starts.lookup k).getD 0 : ℕ)
  ((List.range C).flatMap fun m => (List.range R).reverse.flatMap fun i =>
    (List.range (w i m)).map fun t => ((start (0, i, m) + t : ℕ) : ℤ)) ++
  ((List.range R).reverse.flatMap fun i =>
    [((start (1, i, 0) : ℕ) : ℤ), ((start (1, i, 0) + (v i).toNat : ℕ) : ℤ)]) ++
  ((List.range C).reverse.flatMap fun m => (List.range R).reverse.flatMap fun i =>
    (List.range (wr i m)).map fun t => ((start (2, i, m) + t : ℕ) : ℤ))

/-- rank pattern: each entry replaced by the number of distinct smaller entries -/
def pattern (l : List ℤ) : List ℕ :=
  let d := l.dedup
  l.map fun x => (d.filter (· < x)).length

structure Ctr where
  q : ℕ := 0
  bad : ℕ := 0
  m0 : ℕ := 0
  m1 : ℕ := 0
  m2 : ℕ := 0
  dup : ℕ := 0
  ref : ℕ := 0
  nonScript : ℕ := 0
  tog : ℕ := 0
  len : ℕ := 0
  deriving Repr

def Ctr.add (a b : Ctr) : Ctr :=
  ⟨a.q + b.q, a.bad + b.bad, a.m0 + b.m0, a.m1 + b.m1, a.m2 + b.m2, a.dup + b.dup,
   a.ref + b.ref, a.nonScript + b.nonScript, a.tog + b.tog, a.len + b.len⟩

/-- `ref` counts arrays whose rank pattern differs from the reference construction's; `nonScript` counts
instances whose split is not the reference construction's (and is a valid split). -/
def bandCase (spec : Bool) (R C : ℕ) (M : ℕ → ℕ → Bool) (sc : ℕ) (v : ℕ → Bool) : Ctr := Id.run do
  let W := 3 * R + 1
  let Lb := splitL R C M sc
  let Rb := splitR R C M sc
  let a := bandArr R C W Lb Rb v
  let mut c : Ctr := {}
  if !isSplit R C M Lb Rb then c := { c with bad := c.bad + 1000000 }
  if (List.range C).any fun m => (List.range R).any fun i => Lb m i != bandLb C M m i then
    c := { c with nonScript := 1 }
  if pattern (vals a) != pattern (bandValsScript R C Lb Rb v) then c := { c with ref := c.ref + 1 }
  if (vals a).dedup.length < (vals a).length then c := { c with dup := 1 }
  if C ≠ 0 ∧ a.length != C * R * (3 * R + 4) + 2 * R + ((List.range R).map (fun i => (M 0 i).toNat)).sum then
    c := { c with len := c.len + 1 }
  for j in List.range C do
    let l := bandQL R C W Lb j
    let r := bandQR R C W Lb Rb j
    let ans := if spec then rangeLis a l r else rangeLisP a l r
    let m := maxPlus R (M j) v
    c := { c with q := c.q + 1, bad := c.bad + (if ans = bandK R C j + m then 0 else 1),
                  m0 := c.m0 + (if m = 0 then 1 else 0), m1 := c.m1 + (if m = 1 then 1 else 0),
                  m2 := c.m2 + (if m = 2 then 1 else 0) }
  for i in List.range R do
    for b in [false, true] do
      if bandArr R C W Lb Rb (Function.update v i b) !=
          a.set (bandTPos R C W Lb i) (some (bandTVal C W i b)) then
        c := { c with tog := c.tog + 1 }
  return c

/-- every `M`, every `v`, and two splits per instance: the reference construction's and one from `lcg` -/
def bandSweep (spec : Bool) (R C : ℕ) : Ctr :=
  (List.range (2 ^ (R * C + R))).foldl
    (fun c code =>
      let M := matOf R code
      let v := vecOf (code / 2 ^ (R * C))
      (c.add (bandCase spec R C M 0 v)).add (bandCase spec R C M (lcg code / 4096) v)) {}

def bandRandom (R C trials seed : ℕ) : Ctr :=
  (List.range trials).foldl (fun c t =>
    let s := lcg (seed + 31 * t)
    c.add (bandCase false R C (matOf R (s / 4096)) (lcg (s + 1) / 4096) (vecOf (lcg s / 4096)))) {}

#eval s!"A spec  R=1 C=1: {repr (bandSweep true 1 1)}"
#eval s!"A spec  R=1 C=2: {repr (bandSweep true 1 2)}"
#eval s!"A exh   R=2 C=1: {repr (bandSweep false 2 1)}"
#eval s!"A exh   R=2 C=2: {repr (bandSweep false 2 2)}"
#eval s!"A exh   R=3 C=2: {repr (bandSweep false 3 2)}"
#eval s!"A exh   R=2 C=3: {repr (bandSweep false 2 3)}"
#eval s!"A exh   R=1 C=4: {repr (bandSweep false 1 4)}"
#eval s!"A exh   R=4 C=1: {repr (bandSweep false 4 1)}"
#eval s!"A rand  R=4 C=4: {repr (bandRandom 4 4 12 1)}"
#eval s!"A rand  R=6 C=3: {repr (bandRandom 6 3 12 2)}"
#eval s!"A rand  R=3 C=6: {repr (bandRandom 3 6 12 3)}"
-- the size quoted in the report: N = 13,344 for C = R = 16 (M = 0)
#eval (bandArr 16 16 49 (bandLb 16 (matOf 16 0)) (bandRb 16 (matOf 16 0)) (vecOf 0)).length

/-! ### Mutants (each must fail) -/

/-- failures of the formula with the given `Lb`, `Rb` and constant offset `off` (control: 0) -/
def mutA (R C : ℕ) (off : ℕ) (Lbf Rbf : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool) : ℕ :=
  ((List.range (2 ^ (R * C + R))).map fun code =>
    let M := matOf R code
    let v := vecOf (code / 2 ^ (R * C))
    let W := 3 * R + 1
    ((List.range C).filter fun j =>
      rangeLisP (bandArr R C W (Lbf M) (Rbf M) v) (bandQL R C W (Lbf M) j)
          (bandQR R C W (Lbf M) (Rbf M) j) != bandK R C j + off + maxPlus R (M j) v).length).sum

#eval s!"A control, R=2 C=2: failures {mutA 2 2 0 (bandLb 2) (bandRb 2)} (must be 0)"
#eval s!"A mutant constant +1, R=2 C=2: failures {mutA 2 2 1 (bandLb 2) (bandRb 2)} of {2 ^ 6 * 2} (must be > 0)"
#eval s!"A mutant split Lb = Rb = 0 (not a BandSplit), R=2 C=2: failures {mutA 2 2 0 (fun _ _ _ => false) (fun _ _ _ => false)} of {2 ^ 6 * 2} (must be > 0)"
#eval s!"A mutant split Lb = 1, Rb = 0 (not a BandSplit), R=2 C=2: failures {mutA 2 2 0 (fun _ _ _ => true) (fun _ _ _ => false)} of {2 ^ 6 * 2} (must be > 0)"
