import Tests.Curve.PTest
import RangeLIS.Curve.PLayer
import RangeLIS.Curve.PTrace

/-!
# Runs of `layerT`, `Nest.pathsT`, `Nest.tracesT` and `Nest.atT` on random layers, against brute force, with planted errors

**Paper:** `lem:sources`.

`n` slots with at most one height each, `r` sources in distinct slots, `g + 1` coarse cuts.  The services of a role are exact tables; a call costs its length + 1, and one unit of a digit in the base `2 ^ 40` that belongs to the role and the service.
**What is compared.**  Every visit (role, entrance, exit, note) with the least path that is computed from right to left, and the value.  The cost gives the largest number of calls of one service of one role; the claim of (16) is that this number grows with `log` of the number of requests only.

**Planted errors** (each must be found): the starting child is asked at the exit of the request and not at its true terminal (`exit`); the edges begin one cut too late (`late`); all requests of a node go to the starting child of the first (`mix`); the names of the chunks are moved by one (`chunk`); the requests one after the other (`single`), which has right answers and too many calls.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass.RoleTest

open RangeLIS.Curve.Net (Role Visit)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Pass.Test (Tag best pieces big)
open Steps

inductive Err where
  | none | exit | late | mix | chunk | single
deriving DecidableEq, Repr

/-- `Nest.pathsT` with a place for an error. -/
def pathsE (x : Err) (T : Tools Tag) (b h : ℕ) : {m : ℕ} → Nest m → List (ℤ × ℤ) → Steps (List (List (Visit Tag) × ℤ))
  | _, .zero, L => mapL (fun _ => ([], 0)) L
  | _, .row _ _ _ _ _ _ _, [] => do tick; return []
  | _, .row _ g cut a n₁ id kid, q :: L => do
    tick
    let A ← traverseL (fun q : ℤ × ℤ => do
      let l ← T.low q.1
      return (⟨q.1, l, q.2, q.2⟩ : Req)) (q :: L)
    let W ← rowT (T.crew cut a n₁ id fun k => (kid k).solveT T b h) g b h A
    let X ← zipT (fun (q : ℤ × ℤ) (w : Way Tag) => (q, w)) (q :: L) W
    let B ← traverseL (fun z : (ℤ × ℤ) × Way Tag => do
      let t ← tailT (roleOf cut a n₁ id) a z.1.1 0 z.2.low z.2.lowN
      return (z.1.1, t.1, if x = .exit then z.1.2 else t.2.1, if x = .late then t.2.2.tail else t.2.2)) X
    let B := if x = .mix then B.map fun b => (b.1, (B.headD default).2.1, b.2.2) else B
    let E ← splitT (fun k => pathsE x T b h (kid k)) g B
    zipT (fun e (w : Way Tag) => (e, headV w.runs)) E W

/-- The names of the first row moved by one. -/
def shift {m : ℕ} : Nest m → Nest m
  | .zero => .zero
  | .row w g cut a n₁ id kid => .row w g cut (fun k => if k < g then min n₁ (a k + 1) else a k) n₁ id kid

def shiftKids {m : ℕ} : Nest m → Nest m
  | .zero => .zero
  | .row w g cut a n₁ id kid => .row w g cut a n₁ id fun k => shift (kid k)

structure Layer where
  n : ℕ
  e : ℕ
  /-- the height in the slot `s + 1`, `0` for no point, before and now -/
  pts : Bool → Array ℕ
  src : Array (ℕ × ℕ)
  g : ℕ
  cut : ℕ → ℤ
  F : ℕ
  m : ℕ

/-- Longest chains in the slots `(c, c']` with heights in `(l, x]`, for all `x`; `l` and all below have `0`. -/
def Layer.lens (I : Layer) (s : Bool) (c c' l : ℕ) : Array ℤ :=
  (List.range (c' - c)).foldl (fun v k =>
    let h := (I.pts s)[c + k]!
    if h ≤ l then v else let u := v[h - 1]! + 1; v.mapIdx fun x a => if h ≤ x then max a u else a) (Array.replicate (I.e + 1) 0)

def Layer.first (I : Layer) (k : ℕ) : ℤ := ((List.range I.src.size).find? fun i => ((I.src[i]!).1 : ℤ) ≤ I.cut k).elim (I.src.size : ℤ) fun i => (i : ℤ)

/-- The score of the source `i` at the cut `c`. -/
def Layer.score (I : Layer) (s : Bool) (i : ℤ) (c : ℤ) : Array ℤ := let q := I.src[i.toNat]!; I.lens s q.1 c.toNat q.2

def Layer.low (I : Layer) (i : ℤ) : ℤ := (I.src[i.toNat]!).2

/-- The services of a role. -/
def Layer.desk (I : Layer) (r : Role) : Desk Tag :=
  let win (s : Bool) (i j lo hi : ℤ) (add : ℤ → ℤ) : ℤ × ℤ :=
    let v := I.score s i r.x
    best (fun x => if lo ≤ x ∧ x ≤ hi then v[x.toNat]! + add x + (I.lens true r.x.toNat r.y.toNat x.toNat)[j.toNat]! else -1000) (I.low i) j
  let ice (i j : ℤ) := win false i j 0 I.e fun _ => 0
  let gap (i j : ℤ) : ℤ := (ice i j).1 - (I.score false i r.y)[j.toNat]!
  let note (j : ℤ) (v : ℤ × ℤ) : Hit Tag := ⟨v.1, v.2, (r.id, v.2, j)⟩
  Desk.mk (fun L => ⟨L.map fun p => note p.j (win false p.i p.j p.x₀ p.x₁ fun x => (p.runs.find? fun q => q.1 ≤ x ∧ x ≤ q.2.1).elim (-1000) (·.2.2)), L.length + 1 + big ^ (1 + 3 * r.id)⟩)
    (fun L => ⟨L.map fun x => note x.2 (ice x.1 x.2), L.length + 1 + big ^ (2 + 3 * r.id)⟩) (fun i j => ⟨(I.score false i r.y)[j.toNat]!, 1⟩)
    (Screen.mk (fun L => ⟨L.map fun x => gap x.1 x.2, L.length + 1 + big ^ (3 + 3 * r.id)⟩)
      (fun L => ⟨L.map fun b => (match pieces (gap b.r₁) b.c₁ b.c₂ with | [p] => some p.2.2 | _ => none), L.length + 1 + big ^ (3 + 3 * r.id)⟩))

def Layer.tools (I : Layer) : Tools Tag := ⟨0, I.e, fun i => ⟨I.low i, 1⟩, I.desk⟩

def Layer.tree (I : Layer) (x : Err) : Nest (I.m + 1) :=
  let N := (layerT (fun i => ⟨(I.src[i.toNat]!).1, 1⟩) I.F I.m 0 I.g I.cut I.first (I.src.size - 1)).val
  if x = .chunk then shiftKids N else N

/-- The least path, from right to left, by the slots only. -/
def Layer.truth (I : Layer) (N : Nest (I.m + 1)) (i j : ℤ) : List (Visit Tag) :=
  (N.route i).foldr (fun r A =>
    let j' := (A.head?.map Visit.x).getD j
    let v := I.score true i r.x
    let x := (best (fun x => v[x.toNat]! + (I.lens true r.x.toNat r.y.toNat x.toNat)[j'.toNat]!) (I.low i) j').2
    ⟨r, x, j', (r.id, x, j')⟩ :: A) []

def same (A B : List (Visit Tag)) : Bool := A.length == B.length && (A.zip B).all fun q => decide (q.1.role.id = q.2.role.id ∧ q.1.role.x = q.2.role.x ∧ q.1.role.y = q.2.role.y ∧ q.1.x = q.2.x ∧ q.1.j = q.2.j ∧ q.1.note = q.2.note)

/-- A chain of roles from the slot of the source to the last cut. -/
def linked (c d : ℤ) : List Role → Bool
  | [] => decide (c = d)
  | r :: L => decide (r.x = c ∧ r.x < r.y) && linked r.y d L

/-- `[wrong, requests, changed values, wrong routes, routes with a role of a starting tree, longest route, roles, wrong lists of roles over a slot, largest number of calls of one service of one role, height of the trees]`. -/
def run (x : Err) (I : Layer) (Q : List (ℤ × ℤ)) : List ℕ :=
  let N := I.tree x
  let b := Nat.clog 2 (I.e + 1)
  let h := Nat.clog 2 (Q.length + 1)
  let paths (L : List (ℤ × ℤ)) := if x = .none ∨ x = .single then N.pathsT I.tools b h L else pathsE x I.tools b h N L
  let R := if x = .single then Q.foldl (fun (R : Steps (List (List (Visit Tag) × ℤ))) q => do let A ← R; let B ← paths [q]; return A ++ B) (return []) else paths Q
  let last := I.cut I.g
  let ok (q : ℤ × ℤ) (a : List (Visit Tag) × ℤ) : Bool := same a.1 (I.truth N q.1 q.2) && decide (a.2 = (I.score true q.1 last)[q.2.toNat]! - (I.score false q.1 last)[q.2.toNat]!)
  let ids := N.roles.map Role.id
  [((Q.zip R.val).filter fun q => !ok q.1 q.2).length + (if R.val.length = Q.length then 0 else 1000), Q.length, (R.val.filter fun a => a.2 ≠ 0).length,
    (Q.filter fun q => !linked (I.src[q.1.toNat]!).1 last (N.route q.1)).length + (if ids.eraseDups.length = ids.length then 0 else 1000), (Q.filter fun q => (N.route q.1).any fun r => decide (r.id < 2 * I.src.size)).length,
    (Q.map fun q => (N.route q.1).length).foldl max 0, N.roles.length,
    ((List.range (I.n + 1)).filter fun c => decide ((((N.atT 5 c).val.map Role.id).toArray.qsort (· < ·)).toList ≠ (((N.roles.filter fun r => r.x < c ∧ (c : ℤ) ≤ r.y).map Role.id).toArray.qsort (· < ·)).toList)).length,
    (ids.flatMap fun k => (List.range 3).map fun c => R.cost / big ^ (1 + 3 * k + c) % big).foldl max 0, I.m]

/-- A random layer with `b` ordered requests; `rep`: the list is given to `tracesT` with every request three times. -/
def layer (n e r g F m ev b seed : ℕ) : Layer × List (ℤ × ℤ) := Id.run do
  let mut st := mkStdGen seed
  let mut A : Array ℕ := Array.replicate n 0
  let draw (st : StdGen) (n k lo hi : ℕ) : List ℕ × StdGen := Id.run do
    let mut st := st
    let mut L : List ℕ := []
    for _ in [0 : n] do
      if L.length < k then
        let (z, st') := randNat st lo hi; st := st'
        if z ∉ L then L := z :: L
    return (L, st)
  for s in [0 : n] do
    let (z, st') := randNat st 1 (e + e / 3); st := st'
    if z ≤ e ∧ z ∉ A.toList then A := A.set! s z
  let A₀ := A
  for _ in [0 : ev] do
    let (s, st') := randNat st 0 (n - 1); st := st'
    let (z, st') := randNat st 1 e; st := st'
    if A[s]! ≠ 0 then A := A.set! s 0 else if z ∉ A.toList then A := A.set! s z
  let (cs, st') := draw st (20 * g) g 1 (n - 1); st := st'
  let (ss, st') := draw st (20 * r) r 0 (n - 1); st := st'
  let mut hs : List ℕ := []
  for _ in ss do
    let (z, st') := randNat st 0 (e - 1); st := st'
    hs := z :: hs
  let cs := cs.toArray.qsort (· < ·)
  let I : Layer := ⟨n, e, fun s => if s then A else A₀, (ss.toArray.qsort (· > ·)).zip (hs.toArray.qsort (· < ·)), cs.size, fun k => ((cs[k]?).getD n : ℕ), F, m⟩
  let mut is : List ℕ := []
  let mut js : List ℕ := []
  for _ in [0 : b] do
    let (i, st') := randNat st 0 (ss.length - 1); st := st'
    let (j, st') := randNat st 0 e; st := st'
    is := i :: is; js := j :: js
  let Q := (is.toArray.qsort (· < ·)).toList.zip (js.toArray.qsort (· < ·)).toList
  return (I, (Q.map fun q => ((q.1 : ℤ), (q.2 : ℤ))).filter fun q => I.low q.1 ≤ q.2)

/-- Sums over the seeds; maxima for the longest route and the calls. -/
def total (x : Err) (n e r g F m ev b seeds from_ : ℕ) : List ℕ :=
  (List.range seeds).foldl (fun a s =>
    let q := layer n e r g F m ev b (from_ + s)
    (List.zipWith Prod.mk a (run x q.1 q.2)).mapIdx fun k z => if k = 5 ∨ k = 8 ∨ k = 9 then max z.1 z.2 else z.1 + z.2) (List.replicate 10 0)

/-- `tracesT` on a list in which every request occurs three times, against `pathsT`: `[wrong, answers]`. -/
def traces (n e r g F m ev b seeds from_ : ℕ) : List ℕ :=
  (List.range seeds).foldl (fun a s =>
    let (I, Q) := layer n e r g F m ev b (from_ + s)
    let N := I.tree .none
    let last := I.cut I.g
    let L := Q.flatMap fun q => [q, q, q]
    let R := (N.tracesT I.tools (fun i j => ⟨(I.score false i last)[j.toNat]!, 1⟩) (Nat.clog 2 (e + 1)) (Nat.clog 2 (r + e + 2)) L).val
    List.zipWith (· + ·) a [((L.zip R).filter fun q => !(same q.2.1 (I.truth N q.1.1 q.1.2) && decide (q.2.2 = (I.score true q.1.1 last)[q.1.2.toNat]!))).length + (if R.length = L.length then 0 else 1000), L.length]) [0, 0]

-- right answers: `F ^ (m - 1)` is at least the number of the sources
#eval total .none 12 8 5 2 2 4 6 6 200 0
#eval total .none 24 12 9 3 3 3 8 10 60 1000
#eval total .none 40 16 16 1 2 5 12 12 12 2000
#eval traces 24 12 9 3 3 3 8 10 20 3000
-- calls of one service of one role for 1, 4, 16, 64, 256 requests
#eval (List.range 5).map fun i => (total .none 24 12 9 2 3 3 8 (4 ^ i) 4 4000).drop 8
#eval (List.range 5).map fun i => (total .single 24 12 9 2 3 3 8 (4 ^ i) 4 4000).drop 8
-- planted errors
#eval [Err.exit, .late, .mix, .chunk].map fun x => (total x 24 12 9 3 3 3 8 10 20 1000).take 4

end RangeLIS.Curve.Pass.RoleTest
