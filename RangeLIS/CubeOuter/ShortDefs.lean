module

public import RangeLIS.CubeOuter.Blocks
public import RangeLIS.StaticDefs

/-!
# One short window: the program

A window of the smallest scale answers "what is the best chain that enters the block at a threshold of this window and ends in column `j`" without
pivots: the short transfer reads the score from any threshold to any column. The state has the transfer and two row trees over the row
values `v` (threshold `v - 1`): `t` for the values at the build, `n` for those since. The columns of both trees are all values, old and new, in
two arrays.

* `probe`: the threshold `j` itself, and both trees with both tie rules.
* `shift`: `D` changed by one on an interval: two marks in both trees.
* `admit`: a new value gets a row (and a column), so `n` is built again. `t` stays: its switches are right at every integer column.
* `event`: the transfer reports the bands of thresholds and columns where it changed; their ends are the marks for `t`. `n` is built again.

Nothing is overwritten: the old state stays readable after every operation. Proof: `ShortScene`, `ShortProbe`, `ShortList`, `ShortHeld`,
`ShortGood`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

/-- One short window. `vals` are the values at the build, `news` those since; `base` and `newA` are the same lists as arrays. -/
structure ShortPart (σ τ : Type) where
  s : σ
  vals : List ℤ
  base : Array ℤ
  news : List ℤ
  newA : Array ℤ
  t : τ
  n : τ

namespace O4

variable {σ τ : Type}

/-- An entry of both trees: the best chain that enters at the threshold `v - 1` and ends at a value `≤ j`. -/
def entryE (O : ShortOps σ) (d : ℤ → Steps ℤ) (s : σ) (v j : ℤ) : Steps (Option ℤ) := do
  tick
  if v ≤ j then
    let x ← d (v - 1)
    let y ← O.read s (v - 1) j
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

def probe (O : ShortOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (s : ShortPart σ τ) (j : ℤ) : Steps Found := do
  let x ← d j
  let a ← E.ask (entryE O d s.s) false s.t j
  let b ← E.ask (entryE O d s.s) true s.t j
  let a' ← E.ask (entryE O d s.s) false s.n j
  let b' ← E.ask (entryE O d s.s) true s.n j
  return merge (merge ⟨x, j, j⟩ a b) a' b'

def build (O : ShortOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (w : Win) (pts : List Point) (vals : List ℤ) (_ps : List Point) :
    Steps (ShortPart σ τ) := do
  let s ← O.build w pts
  let base ← toArrayL vals
  let newA ← toArrayL []
  let t ← E.build (entryE O d s) [base, newA] vals
  let n ← E.build (entryE O d s) [base, newA] []
  return ⟨s, vals, base, [], newA, t, n⟩

/-- The ends of the interval as marks, in order also when it is empty. -/
def shiftMarks (I : Jump) : List ℤ :=
  match I.stop with
  | none => [I.first + 1]
  | some b => if I.first ≤ b then [I.first + 1, b + 1] else [b + 1, I.first + 1]

def shift (O : ShortOps σ) (E : TreeOps τ) (_dhi dnew : ℤ → Steps ℤ) (I : Jump) (s : ShortPart σ τ) : Steps (ShortPart σ τ) := do
  let t ← E.repair (entryE O dnew s.s) [s.base, s.newA] (shiftMarks I) s.t
  let n ← E.repair (entryE O dnew s.s) [s.base, s.newA] (shiftMarks I) s.n
  return ⟨s.s, s.vals, s.base, s.news, s.newA, t, n⟩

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

def admit (O : ShortOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (y : ℤ) (s : ShortPart σ τ) : Steps (ShortPart σ τ) := do
  let news ← insertS y s.news
  let newA ← toArrayL news
  let n ← E.build (entryE O d s.s) [s.base, newA] news
  return ⟨s.s, s.vals, s.base, news, newA, s.t, n⟩

/-- The marks of a list of bands. -/
def bandMarks : List Band → Steps (List ℤ)
  | [] => do tick; return []
  | b :: l => do
    tick
    let r ← bandMarks l
    match b.r0 with
    | none => return (b.r1 + 2) :: r
    | some a => return (b.r1 + 2) :: (a + 1) :: r

/-- With more marks than rows the old tree is built again: then the marks need not be sorted, and it is not dearer. -/
def mend (O : ShortOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (g : σ) (ms : List ℤ) (s : ShortPart σ τ) : Steps τ := do
  let k ← lenL ms
  if k ≤ s.base.size then
    let ms ← ofPair (msort (fun a b => decide (a ≤ b)) k ms)
    E.repair (entryE O d g) [s.base, s.newA] ms s.t
  else E.build (entryE O d g) [s.base, s.newA] s.vals

def event (O : ShortOps σ) (E : TreeOps τ) (d : ℤ → Steps ℤ) (z : Point) (add : Bool) (s : ShortPart σ τ) :
    Steps (ShortPart σ τ × ShortPart σ τ × List Band) := do
  let o ← O.event s.s z add
  let ms ← bandMarks o.2.2
  let t ← mend O E d o.2.1 ms s
  let n ← E.build (entryE O d o.2.1) [s.base, s.newA] s.news
  return (⟨o.1, s.vals, s.base, s.news, s.newA, s.t, s.n⟩, ⟨o.2.1, s.vals, s.base, s.news, s.newA, t, n⟩, o.2.2)

end O4

/-- The operations of a short window, from those of the short transfer and of the row trees. -/
def shortPartOps {σ τ : Type} (O : ShortOps σ) (E : TreeOps τ) : PartOps (ShortPart σ τ) (List Band) Found :=
  ⟨O4.build O E, O4.probe O E, O4.shift O E, O4.admit O E, O4.event O E⟩

end DynLIS.CubeOuter
