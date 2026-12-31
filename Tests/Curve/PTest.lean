import RangeLIS.Curve.PProg

/-!
# Runs of `rowT` and `legT` on small physical rows, against brute force, with planted errors

**Paper:** `lem:frozen`, `lem:group-line`, `lem:row`.

`2 g` fine slabs of `W` slots; two fine slabs are one group.  The sources start at fine cuts, so half of them start inside a group and `init` has nonzero changes.  The services are exact tables.
**Prices.**  A call costs its length + 1 (the digit 0 of the cost in the base `2 ^ 40`), and one unit of the digit `1 + 3 k + c` for the group `k`; `c = 0, 1, 2` for `points`, `frozen`, `screen`.  So the cost has the number of calls of each service of each group.
What (15) claims and a run can refute: this number is at most `(h+1)(2d+6)`, `(h+1)(2d+4)`, `(h+1)(d+1)`, where `2^h` bounds the number of requests and `2^d` the heights; it does not grow with the requests in another way.

**Planted errors** (each must be found): a prescribed interval that is one height too short (`short`); no test of the frozen winners (`blind`); no test of the screen (`trust`); runs that are not coalesced after a group (`loose`); the requests one after the other (`single`), which has right answers and too many calls.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass.Test

/-- Longest increasing chain of the heights with `x < h ≤ j`. -/
def lis (P : List ℤ) (x j : ℤ) : ℤ :=
  let r := P.foldl (fun (L : List (ℤ × ℤ)) h => if x < h ∧ h ≤ j then (h, 1 + (L.foldl (fun m p => if p.1 < h then max m p.2 else m) 0)) :: L else L) []
  r.foldl (fun m p => max m p.2) 0

structure Inst where
  g : ℕ
  e : ℤ
  /-- the heights of the fine slabs, at the two dates -/
  pts : Bool → Array (List ℤ)
  /-- the sources: fine cut (not increasing) and height (not decreasing) -/
  src : Array (ℕ × ℤ)

variable (I : Inst)

def Inst.tab (n : ℕ) (f : ℕ → ℤ) : Array ℤ := (Array.range n).map f

/-- All tables: the profiles at the fine cuts. -/
def Inst.prof (s : Bool) : Array (Array (Array ℤ)) :=
  I.src.map fun q => Id.run do
    let n := I.e.toNat + 1
    let mut T : Array (Array ℤ) := Array.replicate (q.1) (Array.replicate n 0)
    let mut v : Array ℤ := Array.replicate n 0
    T := T.push v
    for k in [q.1 : 2 * I.g] do
      let P := (I.pts s)[k]!
      v := Inst.tab n fun j => (List.range (j + 1)).foldl (fun (m : ℤ) (x : ℕ) => if q.2 ≤ (x : ℤ) then max m (v[x]! + lis P (x : ℤ) (j : ℤ)) else m) (-100)
      T := T.push v
    return T

/-- Value and least place of the maximum of `f` on `l … h`. -/
def best (f : ℤ → ℤ) (l h : ℤ) : ℤ × ℤ := (List.range (h - l).toNat).foldl (fun m k => let x := l + 1 + k; let v := f x; if m.1 < v then (v, x) else m) (f l, l)

def pieces (f : ℤ → ℤ) (l h : ℤ) : List Piece :=
  let L := (List.range (h - l + 1).toNat).map fun k => ((l + k, l + k, f (l + k)) : Piece)
  (Steps.val (mergeT L))

/-- The base of the cost. -/
def big : ℕ := 2 ^ 40

def calls (cost k c : ℕ) : ℕ := cost / big ^ (1 + 3 * k + c) % big

/-- The note of a service: group, winner, exit.  So a run can see whether every edge of a path has its own note. -/
abbrev Tag := ℕ × ℤ × ℤ

/-! ### The programs with a place for an error -/

inductive Err where
  | none | short | blind | trust | loose | single
deriving DecidableEq, Repr

/-- `blind`: all frozen winners are said to be the same; `trust`: the screen says that every box is constant. -/
def Err.desk (x : Err) (Q : Desk Tag) : Desk Tag :=
  match x with
  | .blind => { Q with frozen := fun L => do let V ← Q.frozen L; return V.map fun v => { v with site := 0 } }
  | .trust => { Q with screen := { Q.screen with test := fun L => do let V ← Q.screen.test L; return V.map fun v => some (v.getD 0) } }
  | _ => Q

/-- `lineT`, with the error `loose`. -/
def lineE (x : Err) (Q : Desk Tag) (d : ℕ) (L : List Ask) : Steps (List (List Piece)) := do
  if x ≠ .loose then lineT (x.desk Q) d L else
  let A ← Steps.mapL (fun q : Ask => (⟨q.i, q.j₀, q.x₀, q.x₁, q.runs⟩ : Probe)) L
  let V ← Q.points A
  let A' ← Steps.mapL (fun q : Ask => (⟨q.i, q.j₁, q.x₀, q.x₁, q.runs⟩ : Probe)) L
  let V' ← Q.points A'
  let U ← Q.frozen (L.map fun q : Ask => (q.i, q.j₀))
  let U' ← Q.frozen (L.map fun q : Ask => (q.i, q.j₁))
  let S ← spansT L V V' U U'
  batchT (lineStepT Q) (fun _ => Steps.appendL) (d + 1) S

/-- `passT` with `lineE`. -/
def passE (x : Err) (C : Crew Tag) (d : ℕ) : ℕ → ℕ → List Mid → Steps (List (Way Tag))
  | 0, k, M => do
    let M' ← beginT C k M
    Steps.mapL (fun m : Mid => (⟨m.runs.getD [], [m.here.1], [m.here.2], [], []⟩ : Way Tag)) M'
  | m + 1, k, M => do
    let M' ← beginT C k M
    let N ← lineE x (C.desk k) d ((M'.filter fun m : Mid => m.runs.isSome).map Mid.ask)
    let M'' ← stepT M' N
    let W ← passE x C d m (k + 1) M''
    let B ← backAskT false M' W
    let V ← (C.desk k).points B
    let B' ← backAskT true M' W
    let V' ← (C.desk k).points B'
    backT M' W V V'

/-- `rowT`, with the error `short`. -/
def rowE (x : Err) (C : Crew Tag) (g d h : ℕ) (L : List Req) : Steps (List (Way Tag)) := do
  let A ← batchT (fun B => do
    let H ← Steps.traverseL halfT B
    let X ← somesT H
    let cut : List (ℤ × ℤ) → List (ℤ × ℤ) := fun c => if x = .short then (c.dropLast.map fun q => (q.1, max q.1 (q.2 - 1))) ++ c.getLast?.toList else c
    let W ← passE x C d g 0 (X.map fun q => { q.1 with cuts := cut q.1.cuts })
    blockTurnT B H W) (fun w b b' => Steps.appendL b (w :: b')) (h + 1) [⟨L, List.replicate (g + 1) C.d, List.replicate (g + 1) C.e⟩]
  return A.headD []

/-- The error `single`: a call of `rowT` for every request. -/
def rowS (C : Crew Tag) (g d h : ℕ) : List Req → Steps (List (Way Tag))
  | [] => do Steps.tick; return []
  | q :: L => do
    let W ← rowT C g d h [q]
    let r ← rowS C g d h L
    return W ++ r

/-! ### Instances -/

structure Case where
  g : ℕ
  d : ℕ
  h : ℕ
  C : Crew Tag
  L : List Req
  /-- events -/
  D : ℕ
  /-- is the answer right? -/
  ok : Req → Way Tag → Bool
  /-- a source that begins at the first cut, if there is one, and the true runs of its change on its whole line at the cut `k` -/
  leg : Option (ℤ × ℤ) × (ℤ → ℕ → List Piece)

/-- The row of the instance `I` with the tables of all services; `Q` are the requests (name, exits). -/
def mk (I : Inst) (Q : List (ℤ × ℤ × ℤ)) (D : ℕ) : Case :=
  let g := I.g
  let e := I.e
  let r := I.src.size
  let Pf := I.prof false
  let Pt := I.prof true
  let F : ℕ → Bool → ℤ → ℤ → ℤ := fun k s i x => (((if s then Pt else Pf)[i.toNat]!)[2 * k]!)[x.toNat]!
  let Mt := (Array.range g).map fun k => (Array.range (e.toNat + 1)).map fun (x : ℕ) => (Array.range (e.toNat + 1)).map fun (j : ℕ) => lis ((I.pts true)[2 * k]! ++ (I.pts true)[2 * k + 1]!) (x : ℤ) (j : ℤ)
  let M : ℕ → ℤ → ℤ → ℤ := fun k x j => ((Mt[k]!)[x.toNat]!)[j.toNat]!
  let l : ℤ → ℤ := fun i => (I.src[i.toNat]!).2
  let first : ℕ → ℤ := fun k => ((List.range r).find? fun i => (I.src[i]!).1 ≤ 2 * k).elim (r : ℤ) (fun i => (i : ℤ))
  let ice : ℕ → ℤ → ℤ → ℤ × ℤ := fun k i j => best (fun x => F k false i x + M k x j) (l i) j
  let pts : ℕ → List Probe → Steps (List (Hit Tag)) := fun k L =>
    ⟨L.map (fun p => hit k p.j <| best (fun x => if p.x₀ ≤ x ∧ x ≤ p.x₁ then F k false p.i x + corr p.runs x + M k x p.j else -1000) (l p.i) p.j), L.length + 1 + big ^ (1 + 3 * k)⟩
  let frz : ℕ → List (ℤ × ℤ) → Steps (List (Hit Tag)) := fun k L => ⟨L.map (fun x => hit k x.2 <| ice k x.1 x.2), L.length + 1 + big ^ (2 + 3 * k)⟩
  let scr : ℕ → Screen := fun k => Screen.mk
    (fun L => ⟨L.map (fun x => (ice k x.1 x.2).1 - F (k + 1) false x.1 x.2), L.length + 1 + big ^ (3 + 3 * k)⟩)
    (fun L => ⟨L.map (fun b => one (pieces (fun j => (ice k b.r₁ j).1 - F (k + 1) false b.r₁ j) b.c₁ b.c₂)), L.length + 1 + big ^ (3 + 3 * k)⟩)
  let desk : ℕ → Desk Tag := fun k => Desk.mk (pts k) (frz k) (fun i j => ⟨F (k + 1) false i j, 1⟩) (scr k)
  let ini : ℕ → List (ℤ × ℤ × ℤ) → Steps (List (List Piece)) := fun k L =>
    ⟨L.map (fun q => pieces (fun x => F k true q.1 x - F k false q.1 x) q.2.1 q.2.2), L.length + 1⟩
  let C : Crew Tag := Crew.mk 0 e first ini desk
  let L : List Req := Q.filterMap fun q => if l q.1 ≤ q.2.1 then some ⟨q.1, l q.1, q.2.1, q.2.2⟩ else none
  let isPath : ℤ → ℤ → List ℤ → Bool := fun i j p => p.length == g + 1 && p.getD g 0 == j && (List.range g).all fun k =>
    if first k ≤ i then decide (p.getD k 0 = (best (fun x => F k true i x + M k x (p.getD (k + 1) 0)) (l i) (p.getD (k + 1) 0)).2) else decide (p.getD k 0 = l i)
  let noted : ℤ → List ℤ → List Tag → Bool := fun i p N => N.length == g && (List.range g).all fun k => decide (N.getD k default = if first k ≤ i then (k, p.getD k 0, p.getD (k + 1) 0) else default)
  let ok : Req → Way Tag → Bool := fun q w => noted q.i w.low w.lowN && noted q.i w.high w.highN && decide (w.runs = pieces (fun j => F g true q.i j - F g false q.i j) q.j₀ q.j₁) && isPath q.i q.j₀ w.low && isPath q.i q.j₁ w.high
  ⟨g, Nat.clog 2 (e.toNat + 1), Nat.clog 2 (Q.length + 1), C, L, D, ok, if first 0 < r then some (first 0, l (first 0)) else none, fun i k => pieces (fun j => F k true i j - F k false i j) (l i) e⟩
where
  hit (k : ℕ) (j : ℤ) (v : ℤ × ℤ) : Hit Tag := ⟨v.1, v.2, (k, v.2, j)⟩
  one (P : List Piece) : Option ℤ := match P with
    | [p] => some p.2.2
    | _ => none
  corr (P : List Piece) (x : ℤ) : ℤ := (P.find? fun p => p.1 ≤ x ∧ x ≤ p.2.1).elim (-1000) (·.2.2)

/-- One random instance: `r` sources, `ev` events, `b` requests. -/
def case (g : ℕ) (e : ℤ) (W : ℕ) (r ev b : ℕ) (seed : ℕ) : Case := Id.run do
  let mut st := mkStdGen seed
  let mut A : Array (List (Option ℤ)) := Array.replicate (2 * g) (List.replicate W none)
  let mut used : List ℤ := []
  for k in [0 : 2 * g] do
    for w in [0 : W] do
      let (h, st') := randNat st 1 (2 * e.toNat); st := st'
      if (h : ℤ) ≤ e ∧ (h : ℤ) ∉ used then
        A := A.modify k (·.set w (some (h : ℤ))); used := (h : ℤ) :: used
  let A₀ := A
  let mut D := 0
  for _ in [0 : ev] do
    let (k, st') := randNat st 0 (2 * g - 1); st := st'
    let (w, st') := randNat st 0 (W - 1); st := st'
    let (h, st') := randNat st 1 e.toNat; st := st'
    match (A[k]!)[w]! with
    | some h' => A := A.modify k (·.set w none); used := used.erase h'; D := D + 1
    | none => if (h : ℤ) ∉ used then A := A.modify k (·.set w (some (h : ℤ))); used := (h : ℤ) :: used; D := D + 1
  let mut cs : List ℕ := []
  let mut hs : List ℕ := []
  for _ in [0 : r] do
    let (c, st') := randNat st 0 (2 * g); st := st'
    let (h, st') := randNat st 0 e.toNat; st := st'
    cs := c :: cs; hs := h :: hs
  let cs' := (cs.toArray.qsort (· > ·))
  let hs' := (hs.toArray.qsort (· < ·))
  let I : Inst := ⟨g, e, fun s => if s then A.map (·.filterMap id) else A₀.map (·.filterMap id), (cs'.zip hs').map fun q => (q.1, (q.2 : ℤ))⟩
  -- ordered requests
  let mut is : List ℕ := []
  let mut js : List ℕ := []
  for _ in [0 : b] do
    let (i, st') := randNat st 0 (r - 1); st := st'
    is := i :: is
  for _ in [0 : 2 * b] do
    let (j, st') := randNat st 0 e.toNat; st := st'
    js := j :: js
  let is' := is.toArray.qsort (· < ·)
  let js' := js.toArray.qsort (· < ·)
  return mk I ((List.range b).map fun q => ((is'[q]! : ℕ), (js'[2 * q]! : ℕ), (js'[2 * q + 1]! : ℕ))) D

/-- **The case of the frozen winner.**  In front of the group 1 there are the heights 7, 8, 5, and 3, 4 come between 8 and 5; the group has 9, 6, 1, 2.  One source at the bottom; exits 5 … 9.
At both ends the true winner is 5, in the run `4 … 7` with the change 2; the frozen winner is 0 below this run at the exit 5, and 8 above it at 9.  The true change of the score is 1, 2, 1 at the exits 5, 6, 9, while `G^t - Ĝ^t` is equal at both ends and `Ĝ^t - G^u` is zero. -/
def frozenCase : Case := mk ⟨2, 9, fun s => #[if s then [7, 8, 3, 4, 5] else [7, 8, 5], [], [9, 6, 1, 2], []], #[(0, 0)]⟩ [(0, 5, 9)] 2

/-! ### The runs -/

/-- `[wrong, requests, changed answers, answers with more runs, names that start later, calls over the bound, largest number of calls of one service of one group, max of ticks / ((g+1)(b+D+1))]`. -/
def run (x : Err) (c : Case) : List ℕ :=
  let R := if x = .none then rowT c.C c.g c.d c.h c.L else if x = .single then rowS c.C c.g c.d c.h c.L else rowE x c.C c.g c.d c.h c.L
  let n := (List.range c.g).flatMap fun k => [(calls R.cost k 0, (c.h + 1) * (2 * c.d + 6)), (calls R.cost k 1, (c.h + 1) * (2 * c.d + 4)), (calls R.cost k 2, (c.h + 1) * (c.d + 1))]
  [((c.L.zip R.val).filter fun q => !c.ok q.1 q.2).length + (if R.val.length = c.L.length then 0 else 1000), c.L.length,
    (R.val.filter fun w => w.runs.any fun p => p.2.2 ≠ 0).length, (R.val.filter fun w => w.runs.length > 1).length, (c.L.filter fun q => c.C.first 0 > q.i).length,
    n.countP fun q => decide (q.2 < q.1), (n.map Prod.fst).foldl max 0, R.cost % big / ((c.g + 1) * (c.L.length + c.D + 1))]

/-- Sums over the seeds, maxima for the last two. -/
def total (x : Err) (g : ℕ) (e : ℤ) (W r ev b seeds from_ : ℕ) : List ℕ :=
  (List.range seeds).foldl (fun a s => (List.zipWith (· + ·) (a.take 6) ((run x (case g e W r ev b (from_ + s))).take 6)) ++ List.zipWith max (a.drop 6) ((run x (case g e W r ev b (from_ + s))).drop 6)) [0, 0, 0, 0, 0, 0, 0, 0]

/-- `legT` on the whole line of one name: `[wrong cuts, cuts, cuts with more than 2 D + 1 runs, largest number of runs, cuts with a change]`, for `loose` without coalescing. -/
def leg (x : Err) (c : Case) : List ℕ :=
  match c.leg.1 with
  | none => [0, 0, 0, 0, 0]
  | some (i, l) =>
    let P := c.leg.2 i 0
    let R : List (List Piece) := if x = .loose then
        ((List.range c.g).foldl (fun a k => a ++ [((lineE x (c.C.desk k) c.d [⟨i, l, c.C.e, l, c.C.e, a.getLastD []⟩]).val).headD []]) [P])
      else (legT c.d i l c.C.e ((List.range c.g).map c.C.desk) P).val
    [((List.range (c.g + 1)).filter fun k => decide (R.getD k [] ≠ c.leg.2 i k)).length, c.g + 1, (R.filter fun P => 2 * c.D + 1 < P.length).length, (R.map List.length).foldl max 0,
      (R.filter fun P => P.any fun p => p.2.2 ≠ 0).length]

def legs (x : Err) (g : ℕ) (e : ℤ) (W r ev seeds from_ : ℕ) : List ℕ :=
  (List.range seeds).foldl (fun a s => List.zipWith (· + ·) a (leg x (case g e W r ev 1 (from_ + s)))) [0, 0, 0, 0, 0]

-- right answers
#eval total .none 1 6 3 3 3 4 400 0
#eval total .none 2 8 3 4 4 6 400 1000
#eval total .none 4 12 2 6 8 12 300 2000
#eval total .none 6 20 3 8 6 30 60 3000
#eval total .none 3 30 6 6 25 12 60 4000
-- calls: 1, 4, 16, 64, 256, 1024 requests; `h` grows by 2 each time
#eval (List.range 6).map fun i => total .none 3 30 6 6 10 (4 ^ i) 6 5000
#eval (List.range 5).map fun i => total .single 3 30 6 6 10 (4 ^ i) 6 5000
-- planted errors
#eval [Err.short, .trust, .loose].map fun x => total x 2 8 3 4 4 6 400 1000
#eval [Err.short, .trust, .loose].map fun x => total x 3 30 6 6 25 12 60 4000
#eval [Err.none, .blind].map fun x => run x frozenCase
-- one name through 12 groups
#eval legs .none 12 24 2 4 3 60 6000
#eval legs .loose 12 24 2 4 3 60 6000

end RangeLIS.Curve.Pass.Test
