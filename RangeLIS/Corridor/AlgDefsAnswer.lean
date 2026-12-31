module

public import RangeLIS.Corridor.AlgDefsScreen

/-!
# The algorithm, counted (5): best ends and whole profiles of ordered weighted boxes (5; `points`)

Both first screen the boxes. A certified box needs the snapshot only. For the others `points` finds the paths. `profiles` halves the
starts of the box: the best present score minus the best snapshot score, both with the weights of the box, is constant on an interval of
starts if the two pairs of paths from its ends pass `agree`; single starts are read off exactly. At the end the snapshot part of the
difference is added (`Job.convert`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

variable {C : Type}

def mkAsk (S : Split) (q : Req × ℕ) : Steps Ask := do
  tick
  let j ← mkJob S q.1
  return ⟨j, q.2⟩

/-- The asks whose boxes are undecided. -/
def hardAsks : List (Ask × Option ℤ) → Steps (List Ask)
  | [] => do tick; return []
  | (a, v) :: l => do
    tick
    let r ← hardAsks l
    return if v.isNone then a :: r else r

/-- The answer in a certified box. -/
def easyPoint (S : Split) (t : Ask × Option ℤ) : Steps (Option (ℤ × ℕ)) := do
  tick
  match t.2 with
  | none => return none
  | some c =>
    let p ← t.1.job.top S t.1.x
    return some (p.1 + c, p.2)

def pathEnd (p : Path) : Steps (ℤ × ℕ) := do
  tick
  let z ← lastL 0 p.bd
  return (p.score, z)

/-- For ordered weighted boxes, one start each: the best present score with the weights, and its least end. (`points`) -/
def pointsWith (V : Lvl C) (scr : Block C → Bool → List Box → Steps (List (Option ℤ))) (b : Block C) (rev : Bool)
    (qs : List (Req × ℕ)) : Steps (List (ℤ × ℕ)) := do
  tick
  let asks ← traverseL (mkAsk (b.selD rev)) qs
  let bs ← mapL (fun a : Ask => a.job.box) asks
  let vs ← scr b rev bs
  let av ← zipL asks vs
  let easy ← traverseL (easyPoint (b.selD rev)) av
  let hard ← hardAsks av
  let ps ← paths V b rev hard
  let es ← traverseL pathEnd ps
  fill (0, 0) easy es

/-- An interval of starts of a box. (`Interval`) -/
structure Part where
  job : Job
  lo : ℕ
  hi : ℕ

/-- The first and the last start of every interval. -/
def partAsks : List Part → Steps (List Ask)
  | [] => do tick; return []
  | q :: qs => do
    tick
    let r ← partAsks qs
    return ⟨q.job, q.lo⟩ :: ⟨q.job, q.hi⟩ :: r

/-- The value on an interval, if it is known to be constant: a single start is read off. -/
def partVal (t : Part × (Pane × Option ℤ)) : Option (List Run) :=
  if t.1.lo = t.1.hi then some [⟨t.1.lo, t.1.hi, t.2.1.now0.score - t.2.1.old0.score⟩]
  else t.2.2.map fun c => [⟨t.1.lo, t.1.hi, c⟩]

/-- The halves of the undecided intervals. -/
def partHalves : List (Part × Option (List Run)) → Steps (List Part)
  | [] => do tick; return []
  | (q, v) :: l => do
    tick
    let r ← partHalves l
    let m := (q.lo + q.hi) / 2
    return if v.isNone then ⟨q.job, q.lo, m⟩ :: ⟨q.job, m + 1, q.hi⟩ :: r else r

/-- For ordered intervals of starts: the runs of the best present score minus the best snapshot score, both with the weights; `fuel`
depths. -/
def profGo (V : Lvl C) (b : Block C) (rev : Bool) : ℕ → List Part → Steps (List (List Run))
  | 0, _ => do tick; return []
  | fuel + 1, qs => do
    tick
    if qs.isEmpty then return []
    else
      let asks ← partAsks qs
      let ps ← panes V b rev asks
      let vs ← agree V b rev ps
      let pv ← zipL ps vs
      let qv ← zipL qs pv
      let rs ← mapL partVal qv
      let qr ← zipL qs rs
      let next ← partHalves qr
      let low ← profGo V b rev fuel next
      fill2 rs low

/-- All starts of the undecided boxes. -/
def hardParts : List (Job × Option ℤ) → Steps (List Part)
  | [] => do tick; return []
  | (j, v) :: l => do
    tick
    let r ← hardParts l
    return if v.isNone then ⟨j, j.box.x0, j.box.x1⟩ :: r else r

def easyRuns (t : Job × Option ℤ) : Option (List Run) := t.2.map fun c => [⟨t.1.box.x0, t.1.box.x1, c⟩]

/-- Add the snapshot part, and join equal neighbours. -/
def fullRuns (S : Split) (t : Job × List Run) : Steps (List Run) := do
  tick
  let c ← t.1.convert S
  let s ← plusRuns t.2 c
  joinRuns s

/-- For ordered weighted boxes, over all their starts `x`: the best present score with the weights, minus the best snapshot score up to
`y` without offsets. No two neighbouring runs have the same value. `n`: the grid. (`profiles`) -/
def profilesWith (V : Lvl C) (scr : Block C → Bool → List Box → Steps (List (Option ℤ))) (n : ℕ) (b : Block C) (rev : Bool)
    (qs : List Req) : Steps (List (List Run)) := do
  tick
  let jobs ← traverseL (mkJob (b.selD rev)) qs
  let bs ← mapL (fun j : Job => j.box) jobs
  let vs ← scr b rev bs
  let jv ← zipL jobs vs
  let easy ← mapL easyRuns jv
  let hard ← hardParts jv
  let k ← log2S (n + 1)
  let res ← profGo V b rev (k + 2) hard
  let off ← fill [] easy res
  let jo ← zipL jobs off
  traverseL (fullRuns (b.selD rev)) jo

end RangeLIS.Corridor.Alg
