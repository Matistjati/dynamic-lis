import RangeLIS.Short.AlongText
import Tests.Short.OldRowTest

/-!
# Test of `runsT`, `pointsT` and `oneColT` against brute force (no theorem depends on this file)

Ordered families are sums of quadrants `[i ≥ a][s ≥ b]`; an event adds or removes one quadrant, which is a patch through ordered states.  Printed: cases, wrong answers, intervals accepted by lem:hull (a), by (b) alone, refused, steps, size.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Test

open RangeLIS.Curve
open OldRow (Old Req)
open OldRow.Test (draw drawI)

abbrev Quads := List (ℤ × ℤ)
def ev (q : Quads) (x y : ℤ) : ℤ := (q.countP fun a => a.1 ≤ x ∧ a.2 ≤ y : ℕ)

/-- Rows are numbered from `0`; a slope makes middle rows best. -/
structure St where
  (F S : Quads)
  (w : ℤ)

def St.f (T : St) (u : ℤ → ℤ) (i s : ℤ) : ℤ := ev T.F i s + u s + T.w
def St.s (T : St) (v : ℤ → ℤ) (s z : ℤ) : ℤ := ev T.S s z + v z

def rows (n : ℕ) : List ℤ := (List.range (n + 1)).map fun t : ℕ => (t : ℤ)

/-- Maximum, first and last best row. -/
def top (n : ℕ) (h : ℤ → ℤ) : ℤ × ℤ × ℤ := (rows n).foldl (fun b s => if b.1 < h s then (h s, s, s) else if b.1 = h s then (b.1, b.2.1, s) else b) (h 0, 0, 0)

def brute (D : ℤ → ℤ → ℤ) : Screen where
  points L := ⟨L.map fun x => D x.1 x.2, L.length + 1⟩
  test L := ⟨L.map fun b => let c := D b.r₁ b.c₁
    if (rows (b.r₂ - b.r₁).toNat).all fun p => (rows (b.c₂ - b.c₁).toNat).all fun j => D (b.r₁ + p) (b.c₁ + j) = c then some c else none, L.length + 1⟩

def live (n : ℕ) (M : ℤ → ℤ → ℤ) : Solver (ℤ → ℤ) where
  ask w z := ⟨top n fun s => w s + M s z, 1⟩
  shift w up u v := ⟨fun s => if u ≤ s ∧ s ≤ v then (if up then w s + 1 else w s - 1) else w s, 1⟩

def quads (n k : ℕ) : StateM ℕ Quads := do
  let mut q : Quads := []
  for _ in [0:k] do q := (← drawI 0 n, ← drawI 0 n) :: q
  return q

def event (n : ℕ) (T : St) : StateM ℕ St := do
  let left := (← draw 2) = 0
  let q := if left then T.F else T.S
  let q' ← if (← draw 2) = 0 ∧ q ≠ [] then do let j ← draw q.length; pure (q.eraseIdx j) else do pure ((← drawI 0 n, ← drawI 0 n) :: q)
  return if left then { T with F := q' } else { T with S := q' }

def one : StateM ℕ (List ℕ) := do
  let n := 4 + (← draw 9)
  let T : St := ⟨← quads n (← draw 12), ← quads n (← draw 12), 0⟩
  let c ← drawI 0 n
  let sl ← drawI 0 2
  let u : ℤ → ℤ := fun s => -(sl * |s - c|)
  let mut T' := T
  for _ in [0:← draw 4] do T' ← event n T'
  T' := { T' with w := ← drawI (-3) 3 }
  let (F, M, F', M') := (T.f u, T.s 0, T'.f u, T'.s 0)
  let g := fun i z => top n fun s => F i s + M s z
  let g' := fun i z => top n fun s => F' i s + M' s z
  let E : Old (ℤ → ℤ) := ⟨fun _ => live n M, fun i => ⟨F i, 1⟩, fun i s => ⟨F i s, 1⟩, fun s z => ⟨M s z, 1⟩⟩
  let X : Axis := ⟨0, n, 0, n, 0, n⟩
  let Q := brute fun s z => M' s z - M s z
  let mut Bs : List Span := []
  let mut (i, z) := ((0 : ℤ), (0 : ℤ))
  for _ in [0:1 + (← draw 4)] do
    i ← drawI i n
    let z₁ ← drawI z n
    let z₂ ← drawI z₁ n
    z := z₂
    let (lo, hi) := ((g' i z₁).2.1, (g' i z₂).2.1)
    Bs := Bs ++ [⟨i, z₁, z₂, lo, hi, (rows (hi - lo).toNat).map fun s => (lo + s, lo + s, F' i (lo + s) - F i (lo + s))⟩]
  let r := runsT E X Q 6 6 20 Bs
  let ok := r.val.length = Bs.length ∧ (Bs.zip r.val).all fun (B, P) => (rows (B.z₂ - B.z₁).toNat).all fun j =>
    let y := B.z₁ + j
    (P.filter fun p => p.1 ≤ y ∧ y ≤ p.2.1).map (·.2.2) = [(g' B.i y).1 - (g B.i y).1] ∧ P.all fun p => B.z₁ ≤ p.1 ∧ p.2.1 ≤ B.z₂
  -- the test of the whole boxes
  let its := (Bs.filter fun B => B.z₁ + 1 < B.z₂).map fun B => 
    let e := fun z => (⟨z, (g' B.i z).2.1, (g B.i z).2.1, (g' B.i z).1 - (g B.i z).1⟩ : End)
    let S : Strip := ⟨B.i, e B.z₁, e B.z₂, (OldRowMerge B.runs)⟩
    (S.item ((Q.test [S.box]).val.headD none))
  let acc := its.filter fun I => I.accept.isSome
  let byA := acc.filter fun I => I.d₁ = I.tF.getD 0 + I.tσ.getD 0
  -- one column: pivots are the rows, sites the inputs
  let x := (Bs.map Span.i)
  let zc ← drawI 0 n
  let pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ) := fun x l h => ⟨(let t := top (h - l).toNat fun s => F x (l + s) + M (l + s) zc; (t.1, l + t.2.1)), 1⟩
  let o := oneColT (brute fun x p => F' x p - F x p) Q pick 0 n zc 5 6 x
  let ok2 := o.val = x.map fun x => ((g' x zc).1, (g' x zc).2.1)
  return [1, if ok then 0 else 1, if ok2 then 0 else 1, byA.length, acc.length - byA.length, its.length - acc.length, r.cost, o.cost, (r.val.map List.length).sum, Bs.length]
where
  /-- joined runs -/
  OldRowMerge (P : List Piece) : List Piece := (mergeT P).val

def many (g n : ℕ) : List ℕ := Id.run do
  let mut st := g
  let mut a := List.replicate 10 0
  for _ in [0:n] do
    let (c, g1) := one st
    st := g1
    a := List.zipWith (· + ·) a c
  return a

/- cases, wrong (runsT), wrong (oneColT), accepted by (a), by (b) alone, refused, steps of runsT, of oneColT, runs, boxes -/
#eval many 1 400
#eval many 2 400

end RangeLIS.Short.Test
