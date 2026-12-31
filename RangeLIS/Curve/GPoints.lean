import RangeLIS.Curve.GProg

/-!
# One group: the visited terms, and the corrected points (definitions only)

**Paper:** `lem:group-points`.

* `walkT`: **the list of the visited terms**.  The exits do not decrease, so a term is new at a request exactly if its exits begin after the exit of the request before; it is put on the list once.  It also returns, for each request, the terms with its exit.
* `seenT`: the layers of the visited cells, each with the requests `a … e-1` whose exits lie in `Z` (`e` by bisection).
* `onceT`: "Start H **afresh** at this group for this ordered batch": the arrays of the call, `High.solve`, and the answers in the order of the requests.
* `pointsT`: equal neighbours `(i, j)` are asked once ("Allow a common listing for repeated requests"), so H has at most as many requests as there are names and exits together, for lists of any length.
* `frozenT`: "The same calculation … with full domains and zero corrections".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.Curve.High (Ans solve)
open RangeLIS.Curve.Pass (Probe Hit)
open DynLIS.CubeBlock.K3 (last)

variable {σ τ α : Type}

/-! ### The visits -/

/-- `near j`: the terms with the exit `j`; `m`: the number of terms on the list so far; `cur`: those with the exit of the last request `o`; `i`: the number of the next request.  Returned: the new terms, each with its first request, and for every request the terms with its exit, numbered as on the list. -/
def walkT (near : ℤ → Steps (List α)) (box : α → Box) : (m : ℕ) → (cur : List (ℕ × α)) → (o : Option ℤ) → (i : ℤ) → List ℤ → Steps (List (α × ℤ) × List (List (ℕ × α)))
  | _, _, _, _, [] => do tick; return ([], [])
  | m, cur, o, i, j :: J => do
    tick
    let N ← near j
    let N ← filterL (fun x => o.all fun j' => decide (j' < (box x).c₁)) N
    let N' ← numT m N
    let old ← filterL (fun x => decide (j ≤ (box x.2).c₂)) cur
    let cur' ← appendL old N'.1
    let r ← walkT near box N'.2 cur' (some j) (i + 1) J
    let A ← mapL (fun x => (x, i)) N
    let A ← appendL A r.1
    return (A, cur' :: r.2)

/-- The layers of the visited cells. -/
def seenT (J : Array Probe) (H : List (CellS σ τ × ℤ)) : Steps (List (Seen σ τ)) := do
  let N ← numT 0 H
  let A ← traverseL (fun x : ℕ × CellS σ τ × ℤ => do
    let e ← last 0 ((J.size : ℤ) - 1) fun i => return decide ((J.getD i.toNat ⟨0, 0, 0, 0, []⟩).j ≤ x.2.1.box.c₂)
    mapL (fun Y => (⟨x.1, x.2.2, e + 1, x.2.1.box, Y⟩ : Seen σ τ)) x.2.1.layers) N.1
  High.joinL A

/-- The sum of a list of numbers. -/
def addT : List ℕ → Steps ℕ
  | [] => do tick; return 0
  | a :: L => do
    tick
    let r ← addT L
    return a + r

/-- **The most layers at one exit**, of all requests: a number that the search needs and the program has to count. -/
def mostT : List (List (ℕ × CellS σ τ)) → Steps ℕ
  | [] => do tick; return 0
  | N :: L => do
    tick
    let A ← traverseL (fun x : ℕ × CellS σ τ => lenL x.2.layers) N
    let a ← addT A
    let r ← mostT L
    return max a r

/-! ### One batch -/

/-- What the search needs in arrays, and the most layers at one exit. -/
def callT (N : Nums) (V : View σ τ) (L : List Probe) : Steps (Call σ τ × ℕ) := do
  let J ← toArrayL L
  let K ← traverseL (fun p : Probe => do let R ← mergeT p.runs; toArrayL R) L
  let K ← toArrayL K
  let js ← mapL Probe.j L
  let H ← walkT V.high CellS.box 0 [] none 0 js
  let O ← walkT V.low LowS.box 0 [] none 0 js
  let A ← seenT J H.1
  let A ← toArrayL A
  let Z ← mapL Prod.fst O.1
  let Z ← toArrayL Z
  let S ← toArrayL O.2
  let g ← DynLIS.CubeBlock.K3.wide (max A.size Z.size)
  let t ← mostT H.2
  return (⟨N.d, g.1, J, K, A, Z, S⟩, t)

/-- An answer of H with the names of the layers. -/
def hitT (C : Call σ τ) (a : Ans ℕ) : Steps (Hit (Notes ℕ)) := do
  let con ← mapL (fun q : ℕ × ℤ => (((C.A[q.1]?).elim 0 fun Y => Y.lay.name), q.2)) a.con
  return ⟨a.val, a.x, con⟩

/-- **One batch of different requests.** -/
def onceT [Inhabited σ] (N : Nums) (V : View σ τ) (L : List Probe) : Steps (List (Hit (Notes ℕ))) := do
  let c ← callT N V L
  let C := c.1
  let vis ← numT 0 C.A.toList
  let vis ← mapL Prod.fst vis.1
  let R ← solve C.reads C.box (fun i => (C.req i).j) N.L (fun i => (C.req i).x₀) (fun i => (C.req i).x₁) V.d V.e C.J.size vis N.D (c.2 * (N.L + 2) + 1)
  let R ← sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) R
  traverseL (hitT C) R

/-- **P2, corrected points.** -/
def pointsT [Inhabited σ] (N : Nums) (V : View σ τ) (L : List Probe) : Steps (List (Hit (Notes ℕ))) := packT (fun p : Probe => (p.i, p.j)) (onceT N V) L

/-- **P2 at the old inputs**: full site intervals, corrections zero. -/
def frozenT [Inhabited σ] (N : Nums) (V : View σ τ) (low : ℤ → Steps ℤ) (L : List (ℤ × ℤ)) : Steps (List (Hit (Notes ℕ))) := do
  let P ← traverseL (fun x : ℤ × ℤ => do
    let l ← low x.1
    return (⟨x.1, x.2, l, x.2, [(l, x.2, 0)]⟩ : Probe)) L
  pointsT N V P

end RangeLIS.Curve.One
