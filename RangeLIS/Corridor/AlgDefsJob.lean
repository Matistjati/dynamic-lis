module

public import RangeLIS.Corridor.AlgDefsBase

/-!
# The algorithm, counted (2): one weighted box

A request is a box `X × Z` with weights on `Z`. The weight of the end `z` is `B(z, y) + δ(z)`: the snapshot transfer of the blocks that
follow, up to `y ≥ max Z`, and a list of runs `δ`. For the snapshot transfer `C₀` of the block, the split selector of the block
answers `max C₀(x, z) + B(z, y)` over an interval of `z`. A tree over the runs finds the winning run by one comparison per level.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

/-- A weighted box. `runs` covers `z0, …, z1` of the box; the weights reach to `y ≥ z1`. (arguments of `Job::Job`) -/
structure Req where
  box : Box
  y : ℕ
  runs : List Run

/-- A tree over consecutive runs, which cover `lo, …, hi`. For the starts from `cut` on the best end is on the right, before that on
the left. (`sw`) -/
inductive Sel where
  | one (r : Run)
  | two (cut lo hi : ℕ) (a b : Sel)

instance : Inhabited Sel := ⟨.one ⟨0, 0, 0⟩⟩

def Sel.lo : Sel → ℕ
  | .one r => r.lo
  | .two _ lo _ _ _ => lo

def Sel.hi : Sel → ℕ
  | .one r => r.hi
  | .two _ _ hi _ _ => hi

/-- A request with its selector. -/
structure Job extends Req where
  sel : Sel

/-- The run with the least best end for the start `i`. (`Job::pick`) -/
def Sel.pick : Sel → ℕ → Steps Run
  | .one r, _ => do tick; return r
  | .two cut _ _ a b, i => do tick; if i < cut then a.pick i else b.pick i

/-- The best end in a run and in `lo, …, hi`, with the offset of the run. (`Job::cost`) -/
def runBest (S : Split) (y i : ℕ) (r : Run) (lo hi : ℕ) : Steps (ℤ × ℕ) := do
  tick
  let p ← splitBest S i y (max lo r.lo) (min hi r.hi)
  return (p.1 + r.val, p.2)

/-- For the start `i`: is the best end of `b` strictly better than the best end of `a`? -/
def selBeats (S : Split) (y : ℕ) (a b : Sel) (i : ℕ) : Steps Bool := do
  tick
  let ra ← a.pick i
  let rb ← b.pick i
  let pa ← runBest S y i ra ra.lo ra.hi
  let pb ← runBest S y i rb rb.lo rb.hi
  return decide (pa.1 < pb.1)

/-- The tree over a list of runs; `fuel ≥ ⌊log₂ (number of runs)⌋ + 2`. (`Job::build`) -/
def mkSel (S : Split) (y : ℕ) : ℕ → List Run → Steps Sel
  | 0, _ => do tick; return default
  | _ + 1, [] => do tick; return default
  | _ + 1, [r] => do tick; return .one r
  | fuel + 1, r :: s :: l => do
    tick
    let m ← lenL (r :: s :: l)
    let u ← takeL (m / 2) (r :: s :: l)
    let v ← dropL (m / 2) (r :: s :: l)
    let a ← mkSel S y fuel u
    let b ← mkSel S y fuel v
    let cut ← TreeAlg.searchS (selBeats S y a b) 0 (a.hi + 1)
    return .two cut a.lo b.hi a b

/-- Prepare a request. `S`: the split selector of the block. (`Job::Job`) -/
def mkJob (S : Split) (q : Req) : Steps Job := do
  tick
  let m ← lenL q.runs
  let k ← log2S m
  let s ← mkSel S q.y (k + 2) q.runs
  return ⟨q, s⟩

/-- The request with the one end `z` and no weight. (`Job::Job (block, x, z)`) -/
def pairReq (x z : ℕ) : Req := ⟨⟨x, x, z, z⟩, z, [⟨z, z, 0⟩]⟩

/-- It needs no search. -/
def pairJob (x z : ℕ) : Job := ⟨pairReq x z, .one ⟨z, z, 0⟩⟩

/-- The best and least end in `lo, …, hi`, for `i ≤ lo`; `none` if this interval misses the runs. (`Job::query`) -/
def Sel.best (S : Split) (y i lo hi : ℕ) : Sel → Steps (Option (ℤ × ℕ))
  | .one r => do
    tick
    if max lo r.lo ≤ min hi r.hi then
      let p ← runBest S y i r lo hi
      return some p
    else return none
  | .two cut a0 b1 a b => do
    tick
    if hi < a0 ∨ b1 < lo then return none
    else if lo ≤ a0 ∧ b1 ≤ hi then
      let r ← (Sel.two cut a0 b1 a b).pick i
      let p ← runBest S y i r lo hi
      return some p
    else
      let p ← a.best S y i lo hi
      let q ← b.best S y i lo hi
      return better p q

/-- The best snapshot score over the ends in `lo, …, hi` (and in the box, and not before `i`), and the least such end. (`Job::best`) -/
def Job.best (S : Split) (J : Job) (i lo hi : ℕ) : Steps (Option (ℤ × ℕ)) := J.sel.best S J.y i (max i lo) hi

/-- Over the whole box. -/
def Job.top (S : Split) (J : Job) (i : ℕ) : Steps (ℤ × ℕ) := do
  tick
  let p ← J.best S i J.box.z0 J.box.z1
  return p.getD (0, J.box.z1)

/-- The best end in the run `h`, minus the best end anywhere up to `y` without offsets. -/
def convVal (S : Split) (y : ℕ) (h : Run) (i : ℕ) : Steps ℤ := do
  tick
  let p ← runBest S y i h h.lo h.hi
  let f ← splitBest S i y i y
  return p.1 - f.1

/-- The starts `l, …, x1` of the box, whose winning runs are in the given list. For every run: the starts it wins (binary search), the
first of them whose unrestricted best end is not left of the run (binary search), and the runs of the difference on both sides,
where it is monotone. -/
def convGo (S : Split) (J : Job) : List Run → ℕ → Steps (List Run)
  | [], _ => do tick; return []
  | h :: hs, l => do
    tick
    let e ← TreeAlg.searchS (fun i => do let r ← J.sel.pick i; return decide (h.lo < r.lo)) l (J.box.x1 + 1)
    let m ← TreeAlg.searchS (fun i => do let f ← splitBest S i J.y i J.y; return decide (h.lo ≤ f.2)) l e
    let u ← monoRuns (convVal S J.y h) (m - l) l m
    let v ← monoRuns (convVal S J.y h) (e - m) m e
    let r ← convGo S J hs e
    let v' ← appendL v r
    appendL u v'

/-- On the starts of the box: the best snapshot score with the weights, minus the best snapshot score up to `y` without
offsets. (`Job::convert`) -/
def Job.convert (S : Split) (J : Job) : Steps (List Run) := convGo S J J.runs J.box.x0

end RangeLIS.Corridor.Alg
