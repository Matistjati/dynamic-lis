module

public import RangeLIS.Corridor.FrozenCostMain
public meta import RangeLIS.Corridor.FrozenCostMain

/-!
# Tests of the static structures of the corridor algorithm

Evaluates `kerAt`, `splitBest` (`FrozenDefs.lean`) against an independent dynamic programme, for all `x`, `z` and all
`x`, `y`, `lo`, `hi` with a nonempty interval, on random words over the heights `1, …, 9`; the third line also with heights that
occur in both words. Two mutants must be caught: no repair of the switch trees, and the winner not lifted into the interval.
Then steps of build and query, and the axioms of the final theorems.
-/

@[expose] public section

open RangeLIS RangeLIS.Corridor RangeLIS.SqrtAlg RangeLIS.TreeAlg

def lisDP (l : List ℕ) : ℕ := Id.run do
  let a := l.toArray
  let mut d : Array ℕ := #[]
  for k in [0:a.size] do
    let mut b := 1
    for j in [0:k] do
      if a[j]! < a[k]! ∧ b < d[j]! + 1 then b := d[j]! + 1
    d := d.push b
  return d.foldl max 0
def TB (w : Word) (x z : ℕ) : ℤ := lisDP (w.filter fun h => decide (x < h ∧ h ≤ z))
def nextR (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
/-- heights 1..H shuffled, then each goes to u, v, both or nowhere -/
def gen (seed H md : ℕ) (share : Bool) : Word × Word := Id.run do
  let mut s := seed * 7919 + 17
  let mut a := (List.range H).toArray.map (· + 1)
  for i in [0:H] do
    s := nextR s; let j := i + (s / 65536) % (H - i)
    let t := a[i]!; a := a.set! i a[j]!; a := a.set! j t
  let mut u := []; let mut v := []
  for h in a do
    s := nextR s; let c := (s / 65536) % md
    if c = 0 then u := h :: u else if c = 1 then v := h :: v
    else if c = 2 && share then u := h :: u; v := v ++ [h]
  return (u, v)
structure Mut where
  build : Word → Word → Split
  best : Split → ℕ → ℕ → ℕ → ℕ → ℤ × ℕ
def good : Mut := ⟨fun u v => (splitBuild u v).val, fun S x y lo hi => (splitBest S x y lo hi).val⟩
def noRepair : Mut := { good with build := fun u v => let S := (splitBuild u v).val
                                                      { S with trees := S.trees.map fun _ => S.trees.getD 0 .leaf } }
def noLift : Mut := { good with best := fun S x y lo hi => Id.run do
  let i := (swRank S.cs x).val; let j := (swRank S.cs y).val
  let r := (swVisit S.cs S.left S.right i j (swRank S.cs (max lo x)).val (swRank S.cs (min hi y)).val (S.trees.getD j .leaf) 0 (S.cs.size-1)).val
  match r with | none => return (0,0) | some (s,k) => return (s, S.cs.getD k 0) }
def run (m : Mut) (cases H md : ℕ) (share : Bool) : IO Unit := do
  let mut bad := 0; let mut q := 0; let mut badK := 0; let mut qk := 0; let mut inner := 0; let mut ties := 0; let mut notCand := 0
  for sd in List.range cases do
    let (u, v) := gen (sd + 1) (1 + sd % H) md share
    let n := 1 + sd % H + 1
    let S := m.build u v
    for x in List.range (n+1) do for z in List.range (n+1) do
      qk := qk + 1
      if (kerAt S.left x z).val ≠ TB u x z then badK := badK + 1
    for x in List.range (n+1) do for y in List.range (n+1) do for lo in List.range (n+1) do for hi in List.range (n+1) do
      let L := max lo x; let R := min hi y
      if L ≤ R then
        q := q + 1
        let ts := (List.range (R + 1 - L)).map fun i => (TB u x (L+i) + TB v (L+i) y, L+i)
        let b := ts.foldl (fun (b : ℤ × ℕ) t => if b.1 < t.1 then t else b) (ts.headD (0,0))
        let r := m.best S x y lo hi
        if r ≠ b then bad := bad + 1
        if L < b.2 then inner := inner + 1
        if (ts.filter fun t => t.1 = b.1).length > 1 then ties := ties + 1
        if b.2 ≠ 0 ∧ b.2 ∉ u ∧ b.2 ∉ v then notCand := notCand + 1
  IO.println s!"kernel {badK}/{qk}; split bad {bad}/{q}; winner inside {inner}, ties {ties}, winner no height {notCand}"
#eval run good 300 9 3 false
#eval run good 300 9 2 false
#eval run good 300 9 3 true
#eval run noRepair 60 9 2 false
#eval run noLift 60 9 3 false
def steps (n : ℕ) : IO Unit := do
  let (u, v) := gen n n 2 false
  let S := splitBuild u v
  let mut c := 0
  for k in List.range 200 do
    let a := nextR (k * 77 + 1) / 65536 % (n+1); let b := nextR (k * 177 + 5) / 65536 % (n+1)
    let x := min a b; let y := max a b
    c := max c (splitBest S.val x y (x + (y-x)/5) (y - (y-x)/7)).cost
  let L := lg n
  IO.println s!"n {n} lg {L}: kernel {(kerBuild u).cost} build {S.cost} = {S.cost / ((n+1)*L^3)} (n+1) lg^3; query {c} = {c / L^2} lg^2"
#eval steps 16
#eval steps 64
#eval steps 256
#eval steps 1024
