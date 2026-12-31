module

public import RangeLIS.Lower.InferHKNS
public import RangeLIS.Lower.InferClass
public import Tests.Lib.LowerUtil
public meta import RangeLIS.Lower.InferHKNS
public meta import RangeLIS.Lower.InferClass
public meta import Tests.Lib.LowerUtil

/-! Tests for the light model of `RangeLIS/Lower/InferDefs.lean`.

1. The assembled algorithms `asmL1`, `asmL2` with a brute-force structure output `uᵀMv`
   (computed directly by `uMv`, independent of the gadgets) on every pair of random instances.
2. Mutant structures (one query answered off by +2; every query off by −1) make the assembled
   algorithm wrong.
3. Cost: the run's cost is the structure's cost plus `n3·kb·(R+C+1)`; the brute-force
   structure meets `AmortBound` with `U = Q = 1`, and a cost mutant (queries cost `N`) breaks
   `AmortBound` with `Q(N) = N^{1/2}` on a gadget transcript.
4. The exponent conditions and the final inequality of `InferAsym.lean`, in floating point
   on a grid, with a mutant `ε` that must fail.
 -/

@[expose] public section

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Smoke.Lower

/-- Brute-force structure: the state is the array; every operation costs 1, build costs `N`.
Queries by patience sorting (`rangeLisP`, = `rangeLis`, checked in `Tests/LowerRed.lean`). -/
def bf : RLStruct where
  State := Arr
  build a := (a.map some, a.length)
  assign s p y := (s.set p (some y), 1)
  query s l r := ((rangeLisP s l r, s), 1)

/-- Mutant: the query with index `k` (counted from 0 since the build) answers `+2`. -/
def mutOne (k : ℕ) : RLStruct where
  State := Arr × ℕ
  build a := ((a.map some, 0), a.length)
  assign s p y := ((s.1.set p (some y), s.2), 1)
  query s l r := ((rangeLisP s.1 l r + (if s.2 = k then 2 else 0), (s.1, s.2 + 1)), 1)

/-- Mutant: every query answers one less. -/
def mutAll : RLStruct where
  State := Arr
  build a := (a.map some, a.length)
  assign s p y := (s.set p (some y), 1)
  query s l r := ((rangeLisP s l r - 1, s), 1)

/-- Cost mutant: correct, but a query costs `N` (a rescan). -/
def bfScan : RLStruct where
  State := Arr
  build a := (a.map some, a.length)
  assign s p y := (s.set p (some y), 1)
  query s l r := ((rangeLisP s l r, s), s.length)

/-- Pseudo-random pairs; some repeat the vector, select no row, or select every row. -/
def pairsOf (n3 seed : ℕ) : List Pair :=
  (List.range n3).map fun t =>
    let s := lcg (seed * 1000 + t)
    let v := if t % 5 = 3 then vecOf 0 else vecOf (lcg (lcg s) / 4294967296)
    let u := if t % 7 = 2 then vecOf 0 else if t % 7 = 5 then (fun _ => true)
      else vecOf (lcg (lcg (s + 1)) / 4294967296)
    (u, v)

/-- `(bits, wrong bits, ones)` of algorithm `A` against `uMv` on `C × R` (`n1 = C`, `n2 = R`). -/
def score (A : OuMvAlg) (C R n3 code seed : ℕ) : ℕ × ℕ × ℕ :=
  let M := matOf R code
  let ps := pairsOf n3 seed
  let out := (A.run C R n3 M ps).1
  let want := ps.map (fun p => uMv C R M p.1 p.2)
  (want.length + (if out.length = want.length then 0 else 1000000),
    (out.zip want).countP (fun q => q.1 != q.2), want.countP id)

def sweep (A : OuMvAlg) : ℕ × ℕ × ℕ := Id.run do
  let mut acc := (0, 0, 0)
  for R in [1, 2, 3] do
    for C in [1, 2, 3] do
      for k in List.range 4 do
        let s := score A C R 12 (lcg (R * 100 + C * 10 + k) / 65536) (R + C + k)
        acc := (acc.1 + s.1, acc.2.1 + s.2.1, acc.2.2 + s.2.2)
  return acc

-- 1. correctness of the assembled algorithms, brute-force structure
#eval show IO Unit from do
  for (nm, A) in [("L1/GJ", asmL1 3 bf), ("L2/band", asmL2 3 bf)] do
    let (n, w, ones) := sweep A
    IO.println s!"{nm}: {n} bits, {w} wrong, {ones} ones, {n - ones} zeros"
    if w ≠ 0 ∨ ones = 0 ∨ ones = n then throw (IO.userError "assembled algorithm wrong or vacuous")

-- 2. mutants must make the assembled algorithm wrong
#eval show IO Unit from do
  for (nm, A) in [("L1 mutOne", asmL1 3 (mutOne 2)), ("L2 mutOne", asmL2 3 (mutOne 2)),
      ("L1 mutAll", asmL1 3 mutAll), ("L2 mutAll", asmL2 3 mutAll)] do
    let (n, w, _) := sweep A
    IO.println s!"{nm}: {w} wrong of {n}"
    if w = 0 then throw (IO.userError "mutant survived")

-- 3. cost: decomposition, amortised bound of `bf`, cost mutant `bfScan`
/-- `(run cost, structure cost on the flat transcript + n3·kb·(R+C+1), N, t_u, t_q)`. -/
def costCase (fam : GFam) (D : RLStruct) (kb C R n3 code seed : ℕ) : List ℕ :=
  let M := matOf R code
  let ps := pairsOf n3 seed
  let ops := oumvOps C R (fam.data R C M) (fun _ => false) ps
  let ex := (D.exec (D.build (fam.init R C M)).1 ops).2.2
  [((asm fam kb D).run C R n3 M ps).2, ex + n3 * (kb * (R + C + 1)),
    (fam.init R C M).length, numAssign ops, numQuery ops, ex]

#eval show IO Unit from do
  let mut viol := 0
  let mut checked := 0
  for (nm, fam) in [("GJ", gjFam), ("band", bandFam)] do
    for (R, C) in [(1, 1), (2, 2), (3, 2), (2, 3)] do
      let c := costCase fam bf 3 C R 40 (R * 7 + C) 5
      if c[0]! ≠ c[1]! then throw (IO.userError s!"{nm}: cost decomposition wrong {c}")
      -- bf: exec cost = t_u + t_q ≤ (N + t_u)·1 + (N + t_q)·1
      if c[5]! > (c[2]! + c[3]!) + (c[2]! + c[4]!) then throw (IO.userError "bf over AmortBound")
      if c[3]! > 40 * R ∨ c[4]! > 40 * C then throw (IO.userError "t_u or t_q over n3·R, n3·C")
      checked := checked + 1
      -- bfScan: AmortBound with U = 1, Q = N^{1/2} must fail on some transcript
      let s := costCase fam bfScan 3 C R 40 (R * 7 + C) 5
      let N := s[2]!.toFloat
      let bound := (N + s[3]!.toFloat) + (N + s[4]!.toFloat) * N.sqrt
      if s[5]!.toFloat > bound then viol := viol + 1
      IO.println s!"{nm} R={R} C={C}: N={c[2]!} t_u={c[3]!} t_q={c[4]!} run={c[0]!} scan={s[5]!} vs {bound.floor}"
  IO.println s!"{checked} cost cases; cost mutant over AmortBound(1, N^1/2) in {viol}"
  if viol = 0 then throw (IO.userError "cost mutant survived")

-- 4. comp_le and the exponent conditions in floating point
/-- LHS and RHS of `comp_le` at `C = ⌊R^γ⌋`, the largest allowed `N`, `t_u = n3R`, `t_q = n3C`,
`cU = 1`, `kb = 3`. -/
def compSides (Kn p q a b γ ε R : Float) : Float × Float :=
  let C := (R ^ γ).floor
  let n3 := (R * C) ^ 2
  let N := min (Kn * n3) (Kn * R ^ p * C ^ q)
  let lhs := (N + n3 * R) * N ^ a + (N + n3 * C) * N ^ b + n3 * (3 * (R + C + 1))
  let K := 2 ^ (1 - ε) * ((Kn + 1) * (Kn ^ a + Kn ^ b) + 9)
  (lhs, K * C ^ (1 - ε) * R * n3)

def l1Params (a b : Float) : Float × Float :=
  let δ := (1 - 2 * a - b) / 4
  let α := a + δ
  (α / (1 - 2 * α), δ / α)

def l2Params (a b : Float) : Float × Float :=
  let δ := (1 - a - 2 * b) / 4
  let ρ := b + δ
  ((1 - 2 * ρ) / ρ, δ / (1 - 2 * ρ))

#eval show IO Unit from do
  let mut pts := 0
  let mut bad := 0
  let mut mutBad := 0
  for i in List.range 12 do
    for j in List.range 12 do
      let a := i.toFloat / 24
      let b := j.toFloat / 24
      for (line, Kn, p, q, ok, prm) in
          [("L1", 14.0, 1.0, 2.0, decide (2 * a + b < 0.999), l1Params a b),
           ("L2", 10.0, 2.0, 1.0, decide (a + 2 * b < 0.999), l2Params a b)] do
        if !ok then continue
        let (γ, ε) := prm
        let mut mutHit := false
        for e in [1.0, 2, 3, 5, 8, 12, 20, 30, 45, 60] do
          let R := 10 ^ e
          if (R ^ γ).floor < 1 then continue
          let (l, r) := compSides Kn p q a b γ ε R
          pts := pts + 1
          if l > r * 1.000001 then
            bad := bad + 1
            IO.println s!"{line} a={a} b={b} R=1e{e}: {l} > {r}"
          let (l', r') := compSides Kn p q a b γ (2 * ε) R
          if l' > r' then mutHit := true
        if mutHit then mutBad := mutBad + 1
  IO.println s!"comp_le: {pts} points, {bad} violations; mutant 2ε violated on {mutBad} (a,b) cells"
  if bad ≠ 0 ∨ pts = 0 then throw (IO.userError "comp_le violated or vacuous")
  if mutBad = 0 then throw (IO.userError "mutant 2ε survived")
