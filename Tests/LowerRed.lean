module

public import RangeLIS.Lower.L1
public import RangeLIS.Lower.L2
public import Tests.Lib.LowerUtil
public meta import RangeLIS.Lower.L1
public meta import RangeLIS.Lower.L2
public meta import Tests.Lib.LowerUtil

/-! Tests for the reduction statements of L1 and L2 (`RangeLIS/Lower/Reduction.lean`,
`L1.lean`, `L2.lean`): the transcript is answered by the specification and decoded. -/

@[expose] public section

open RangeLIS RangeLIS.Lower Smoke.Lower

/-- `runOps` with patience sorting in place of the spec's `lis` (for arrays the brute
force cannot handle). -/
def runOpsP : Arr → List Op → Arr × List ℕ
  | a, [] => (a, [])
  | a, Op.assign p y :: ops => runOpsP (a.set p (some y)) ops
  | a, Op.query l r :: ops => ((runOpsP a ops).1, rangeLisP a l r :: (runOpsP a ops).2)

/-- One run of `n3` pseudo-random pairs. Returns
`(pairs, wrong bits, bits = 1, bits = 0, rounds with 0 assignments, rounds with R
  assignments, rounds with 0 queries, rounds with C queries, rounds whose final array is not
  arr v, rounds with > R assignments or > C queries, total cost with U = 1, Q = 1,
  wrong bits of the mutant decoder with threshold K + thr)`.
`spec = true` runs `runOps` itself. -/
def redCase (spec : Bool) (C R : ℕ) (G : GadgetData) (M : ℕ → ℕ → Bool) (n3 seed : ℕ) (thr : ℕ) :
    List ℕ := Id.run do
  let mut a := G.arr (vecOf 0)
  let mut vOld := vecOf 0
  let mut o := List.replicate 12 0
  let bump := fun (o : List ℕ) (k : ℕ) (b : Bool) => if b then o.set k (o[k]! + 1) else o
  for t in List.range n3 do
    let s := lcg (seed * 1000 + t)
    -- some rounds repeat the vector, select no row, or select every row
    let v := if t % 5 = 3 then vOld else vecOf (lcg (lcg s) / 4294967296)
    let u := if t % 7 = 2 then vecOf 0 else if t % 7 = 5 then (fun _ => true)
      else vecOf (lcg (lcg (s + 1)) / 4294967296)
    let ops := roundOps C R G vOld u v
    let res := if spec then runOps a ops else runOpsP a ops
    let bitOut := decode C G u res.2
    let want := uMv C R M u v
    let mutOut := ((queryIdx C u).zip res.2).any (fun p => decide (G.K p.1 + thr ≤ p.2))
    o := bump o 0 true
    o := bump o 1 (bitOut != want)
    o := bump o 2 want
    o := bump o 3 (!want)
    o := bump o 4 (numAssign ops == 0)
    o := bump o 5 (numAssign ops == R)
    o := bump o 6 (numQuery ops == 0)
    o := bump o 7 (numQuery ops == C)
    o := bump o 8 (res.1 != G.arr v)
    o := bump o 9 (decide (R < numAssign ops) || decide (C < numQuery ops))
    o := o.set 10 (o[10]! + opsCost 1 1 ops)
    o := bump o 11 (mutOut != want)
    a := res.1
    vOld := v
  return o

def sumL (ls : List (List ℕ)) : List ℕ :=
  ls.foldl (fun acc l => (acc.zip l).map fun p => p.1 + p.2) (List.replicate 12 0)

def hdr := "[pairs, wrong, bit1, bit0, 0 assigns, R assigns, 0 queries, C queries, array≠arr v, over budget, cost(1,1), mutant wrong]"

#eval hdr
-- the specification itself: GJ 1×1 (13–14 cells) and min 1×1, every matrix, 40 pairs each
#eval s!"L1 GJ   spec C=1 R=1: {sumL ((List.range 2).map fun m => redCase true 1 1 (gjData 1 1 (matOf 1 m)) (matOf 1 m) 40 m 1)}"
#eval s!"L2 min  spec Q=1 T=1: {sumL ((List.range 2).map fun m => redCase true 1 1 (minData 1 1 (matOf 1 m)) (matOf 1 m) 40 m 1)}"
#eval s!"L2 band spec C=1 R=1: {sumL ((List.range 2).map fun m => redCase true 1 1 (bandData 1 1 (matOf 1 m)) (matOf 1 m) 40 m 1)}"
-- patience sorting: every 2×2 matrix, then random larger ones
#eval s!"L1 GJ   C=2 R=2: {sumL ((List.range 16).map fun m => redCase false 2 2 (gjData 2 2 (matOf 2 m)) (matOf 2 m) 30 m 3)}"
#eval s!"L2 band C=2 R=2: {sumL ((List.range 16).map fun m => redCase false 2 2 (bandData 2 2 (matOf 2 m)) (matOf 2 m) 30 m 3)}"
#eval s!"L2 min  Q=2 T=2: {sumL ((List.range 16).map fun m => redCase false 2 2 (minData 2 2 (matOf 2 m)) (matOf 2 m) 30 m 3)}"
#eval s!"L1 GJ   C=3 R=5: {sumL ((List.range 6).map fun k => let m := lcg (lcg (k + 11)) / 4294967296; redCase false 3 5 (gjData 5 3 (matOf 5 m)) (matOf 5 m) 25 k 1)}"
#eval s!"L1 GJ   C=5 R=3: {sumL ((List.range 6).map fun k => let m := lcg (lcg (k + 12)) / 4294967296; redCase false 5 3 (gjData 3 5 (matOf 3 m)) (matOf 3 m) 25 k 1)}"
#eval s!"L2 band C=3 R=5: {sumL ((List.range 6).map fun k => let m := lcg (lcg (k + 13)) / 4294967296; redCase false 3 5 (bandData 5 3 (matOf 5 m)) (matOf 5 m) 25 k 1)}"
#eval s!"L2 band C=5 R=3: {sumL ((List.range 6).map fun k => let m := lcg (lcg (k + 14)) / 4294967296; redCase false 5 3 (bandData 3 5 (matOf 3 m)) (matOf 3 m) 25 k 1)}"
#eval s!"L2 min  Q=3 T=5: {sumL ((List.range 6).map fun k => let m := lcg (lcg (k + 15)) / 4294967296; redCase false 3 5 (minData 3 5 (matOf 5 m)) (matOf 5 m) 25 k 1)}"
#eval s!"L2 min  Q=5 T=3: {sumL ((List.range 6).map fun k => let m := lcg (lcg (k + 16)) / 4294967296; redCase false 5 3 (minData 5 3 (matOf 3 m)) (matOf 3 m) 25 k 1)}"
-- "mutant wrong" above is the decoder with threshold K+1 or K+3 instead of K+2: must be > 0

-- maxPlus_eq_two_iff, exhaustively for R ≤ 4
#eval ((List.range 5).all fun R => (List.range (2 ^ R)).all fun a => (List.range (2 ^ R)).all fun b =>
  decide (2 ≤ maxPlus R (vecOf a) (vecOf b)) == (List.range R).any fun i => vecOf a i && vecOf b i)
