module

public import RangeLIS.CubeOuter.Blocks
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.StaticDefs

/-!
# One layer of pivots: the program

A layer answers "what is the best chain that enters the block at some threshold, passes a pivot of the layer, and ends in column `j`". It stores
the legs of the pivots and three row trees:

* `t1`: the rows are the values at the build, the columns are the pivots; an entry is `D (v - 1)` plus the first leg of the pivot;
* `n1`: the same for the values that came since;
* `t2`: the rows are the pivots, the columns are the values; an entry is the weight of the pivot plus its second leg.

The weight of a pivot is the best chain that ends in it. It is not stored: `weight` asks `t1` and `n1`, with both tie rules, and compares with the
threshold equal to the value of the pivot. So a reader of `t2` runs `weight`, and its price is a price inside a price; the depth is two, for every
operation.

* `probe`: asks `t2` with both tie rules and takes the extreme thresholds from the weights of the two extreme pivots.
* `shift`: `D` changed by one on an interval. Two marks for `t1` and `n1`. The pivots whose weight changed are an interval, found with two binary
  searches in the state with the larger profile; its ends are the marks for `t2`. Which state is the larger one is seen at the first value of the
  interval.
* `admit`: a new value gets a row, so `n1` is built again. `t1` and `t2` stay.
* `event`: the legs report the thresholds at which each first half changed; their ends are the marks for `t1`. `n1` and `t2` are built again.

Nothing is overwritten: the old state stays readable after every operation. `half` reads a second leg, `pivot` the point of a pivot. The invariant
is in `LayerScene.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

/-- What is needed to compute a weight: the legs, the pivots, and the trees over the old and the new row values. -/
structure Front (σ τ : Type) where
  legs : σ
  ps : Array Point
  t1 : τ
  n1 : τ

/-- One layer. `nums` are the numbers of the pivots, `base` the values at the build, `news` those since; the numbers and `news` also as arrays. -/
structure Layer (σ τ : Type) where
  front : Front σ τ
  nums : List ℤ
  numA : Array ℤ
  base : Array ℤ
  news : List ℤ
  newA : Array ℤ
  t2 : τ

namespace O3

variable {σ τ : Type}

/-! ### Weights and probes -/

/-- An entry of `t1` and `n1`. -/
def firstE (O : LegOps σ) (d : ℤ → Steps ℤ) (g : σ) (ps : Array Point) (v t : ℤ) : Steps (Option ℤ) := do
  tick
  match ps[t.toNat]? with
  | none => return none
  | some p =>
    if v ≤ p.2 then
      let x ← d (v - 1)
      let y ← O.readF g t.toNat (v - 1)
      return some (x + y)
    else return none

/-- Adds the least and the greatest best row of one tree to what is known. -/
def merge (f : Found) (a b : Option (ℤ × ℤ)) : Found :=
  match a, b with
  | some a, some b =>
    if f.value < a.1 then ⟨a.1, a.2 - 1, b.2 - 1⟩
    else if a.1 = f.value then ⟨f.value, min f.lo (a.2 - 1), max f.hi (b.2 - 1)⟩
    else f
  | _, _ => f

/-- The weight of pivot `t`, with the extreme thresholds. -/
def weight (O : LegOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (f : Front σ τ) (t : ℕ) : Steps Found := do
  tick
  match f.ps[t]? with
  | none => return ⟨0, 0, 0⟩
  | some p =>
    let x ← d p.2
    let a ← E.ask (firstE O d f.legs f.ps) false f.t1 t
    let b ← E.ask (firstE O d f.legs f.ps) true f.t1 t
    let a' ← E.ask (firstE O d f.legs f.ps) false f.n1 t
    let b' ← E.ask (firstE O d f.legs f.ps) true f.n1 t
    return merge (merge ⟨x, p.2, p.2⟩ a b) a' b'

/-- An entry of `t2`. -/
def secondE (O : LegOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (f : Front σ τ) (t j : ℤ) : Steps (Option ℤ) := do
  tick
  match f.ps[t.toNat]? with
  | none => return none
  | some p =>
    if p.2 ≤ j then
      let g ← weight O E d f t.toNat
      let y ← O.readB f.legs t.toNat j
      return some (g.value + y)
    else return none

def probe (O : LegOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (s : Layer σ τ) (j : ℤ) : Steps (Option (Found × ℕ × ℤ)) := do
  let a ← E.ask (secondE O E d s.front) false s.t2 j
  let b ← E.ask (secondE O E d s.front) true s.t2 j
  match a, b with
  | some a, some b =>
    let f ← weight O E d s.front a.2.toNat
    let g ← weight O E d s.front b.2.toNat
    return some (⟨a.1, f.lo, g.hi⟩, a.2.toNat, f.value)
  | _, _ => return none

def half (O : LegOps σ) (s : Layer σ τ) (t : ℕ) (j : ℤ) : Steps ℤ := O.readB s.front.legs t j

/-- The point of pivot number `t`. -/
def pivot (s : Layer σ τ) (t : ℕ) : Steps Point := do
  tick
  return s.front.ps.getD t (0, 0)

/-! ### Build -/

/-- `i, i + 1, …`, `n` numbers. -/
def upto : ℕ → ℤ → Steps (List ℤ)
  | 0, _ => do tick; return []
  | n + 1, i => do
    tick
    let l ← upto n (i + 1)
    return i :: l

def build (O : LegOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (w : Win) (pts : List Point) (vals : List ℤ) (ps : List Point) :
    Steps (Layer σ τ) := do
  let g ← O.build w pts ps
  let pA ← toArrayL ps
  let nums ← upto pA.size 0
  let numA ← toArrayL nums
  let base ← toArrayL vals
  let newA ← toArrayL []
  let t1 ← E.build (firstE O d g pA) [numA] vals
  let n1 ← E.build (firstE O d g pA) [numA] []
  let t2 ← E.build (secondE O E d ⟨g, pA, t1, n1⟩) [base, newA] nums
  return ⟨⟨g, pA, t1, n1⟩, nums, numA, base, [], newA, t2⟩

/-! ### A change of the profile -/

/-- The interval is not empty. -/
def full (I : Jump) : Bool :=
  match I.stop with
  | none => true
  | some b => decide (I.first < b)

def shiftMarks (I : Jump) : List ℤ :=
  match I.stop with
  | none => [I.first + 1]
  | some b => [I.first + 1, b + 1]

/-- The first pivot whose least threshold is at or after the start of the interval, and the first one whose greatest threshold is past its end; `d`
reads the larger profile, and the trees are right for it. -/
def gains (O : LegOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (f : Front σ τ) (I : Jump) : Steps (ℤ × ℤ) := do
  let a ← K3.first 0 ((f.ps.size : ℤ) - 1) fun t => do
    let g ← weight O E d f t.toNat
    return decide (I.first ≤ g.lo)
  match I.stop with
  | none => return (a, (f.ps.size : ℤ))
  | some b =>
    let z ← K3.first 0 ((f.ps.size : ℤ) - 1) fun t => do
      let g ← weight O E d f t.toNat
      return decide (b ≤ g.hi)
    return (a, z)

def shift (O : LegOps σ) (E : TreeOps τ) (dhi dnew : ℤ → Steps ℤ) (I : Jump) (s : Layer σ τ) : Steps (Layer σ τ) := do
  tick
  if full I then
    let x ← dhi I.first
    let y ← dnew I.first
    let t1 ← E.repair (firstE O dnew s.front.legs s.front.ps) [s.numA] (shiftMarks I) s.front.t1
    let n1 ← E.repair (firstE O dnew s.front.legs s.front.ps) [s.numA] (shiftMarks I) s.front.n1
    let r ← gains O E dhi (if x = y then ⟨s.front.legs, s.front.ps, t1, n1⟩ else s.front) I
    let t2 ← E.repair (secondE O E dnew ⟨s.front.legs, s.front.ps, t1, n1⟩) [s.base, s.newA] (if r.1 ≤ r.2 then [r.1, r.2] else [r.2, r.1]) s.t2
    return { s with front := ⟨s.front.legs, s.front.ps, t1, n1⟩, t2 := t2 }
  else return s

/-! ### A new row value -/

/-- Insert into a sorted list without repetitions. -/
def insertS (y : ℤ) : List ℤ → Steps (List ℤ)
  | [] => do tick; return [y]
  | x :: l => do
    tick
    if y < x then return y :: x :: l
    else if y = x then return x :: l
    else
      let r ← insertS y l
      return x :: r

def admit (O : LegOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (y : ℤ) (s : Layer σ τ) : Steps (Layer σ τ) := do
  let news ← insertS y s.news
  let newA ← toArrayL news
  let n1 ← E.build (firstE O d s.front.legs s.front.ps) [s.numA] news
  return { s with front := ⟨s.front.legs, s.front.ps, s.front.t1, n1⟩, news := news, newA := newA }

/-! ### A point appears or disappears -/

/-- The ends of the reported intervals of thresholds. -/
def bandMarks : List (Option Band × Option Jump) → Steps (List ℤ)
  | [] => do tick; return []
  | o :: l => do
    tick
    let r ← bandMarks l
    match o.1 with
    | none => return r
    | some b =>
      match b.r0 with
      | none => return (b.r1 + 2) :: r
      | some a => return (b.r1 + 2) :: (a + 1) :: r

def event (O : LegOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (z : Point) (add : Bool) (s : Layer σ τ) :
    Steps (Layer σ τ × Layer σ τ × Array (Option Jump)) := do
  let o ← O.event s.front.legs z add
  let ms ← bandMarks o.2.2
  let n ← lenL ms
  let ms ← ofPair (msort (fun a b => decide (a ≤ b)) n ms)
  let t1 ← E.repair (firstE O d o.2.1 s.front.ps) [s.numA] ms s.front.t1
  let n1 ← E.build (firstE O d o.2.1 s.front.ps) [s.numA] s.news
  let t2 ← E.build (secondE O E d ⟨o.2.1, s.front.ps, t1, n1⟩) [s.base, s.newA] s.nums
  let gs ← mapL Prod.snd o.2.2
  let gs ← toArrayL gs
  return ({ s with front := ⟨o.1, s.front.ps, s.front.t1, s.front.n1⟩ }, { s with front := ⟨o.2.1, s.front.ps, t1, n1⟩, t2 := t2 }, gs)

end O3

/-- The operations of one layer, from those of the legs and of the row trees. -/
def layerOps {σ τ : Type} (O : LegOps σ) (E : TreeOps τ) : PartOps (Layer σ τ) (Array (Option Jump)) (Option (Found × ℕ × ℤ)) :=
  ⟨O3.build O E, O3.probe O E, O3.shift O E, O3.admit O E, O3.event O E⟩

end DynLIS.CubeOuter
