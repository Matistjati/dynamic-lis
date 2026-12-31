module

public import RangeLIS.Corridor.AlgDefsJob

/-!
# The algorithm, counted (3): the procedures of a level, and canonical paths by bisection

`Ops B` is what a block needs from its children of type `B`. `Lvl C` holds the three steps in which a leaf and a node
differ; `paths`, `compare`, `points` and `profiles` are written once for both.

`paths` answers an ordered list of asks (weighted box, start) with the canonical present paths: the least best end, then backwards the
greatest best predecessor at every boundary. The midpoints of all open spans are solved together; at every boundary a midpoint only looks
between the paths of its two solved neighbours.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

/-- The counted procedures of the blocks of one height that the height above calls. The second argument is the direction. -/
structure Ops (B : Type) where
  /-- `join b rev x y lo hi`: the best split `t` in `lo, …, hi` (and `x ≤ t ≤ y`) of the snapshot of `b` and the blocks that follow it, and the
  least such `t` (`View::join`) -/
  join : B → Bool → ℕ → ℕ → ℕ → ℕ → Steps (ℤ × ℕ)
  /-- for ordered boxes: the constant value of (present − snapshot), or `none` = undecided (`screen`) -/
  screen : B → Bool → List Box → Steps (List (Option ℤ))
  /-- for ordered weighted boxes with one start each: the best present score and its least end (`points`) -/
  points : B → Bool → List (Req × ℕ) → Steps (List (ℤ × ℕ))
  /-- for ordered weighted boxes: over all starts, the best present score minus the best snapshot score up to `y` without offsets (`profiles`) -/
  profiles : B → Bool → List Req → Steps (List (List Run))

/-- A path: its score with the weight of its end, and its heights at the boundaries `0, …, k`. (`Path`) -/
structure Path where
  score : ℤ
  bd : List ℕ

instance : Inhabited Path := ⟨⟨0, []⟩⟩

/-- The question for a best path from the start `x` in the box of a job. (`Ask`) -/
structure Ask where
  job : Job
  x : ℕ

instance : Inhabited Ask := ⟨⟨pairJob 0 0, 0⟩⟩

/-- An ask between two solved neighbours: their boundaries, `none` if there is no neighbour. -/
structure Mid where
  ask : Ask
  lb : Option (List ℕ)
  rb : Option (List ℕ)

/-- The steps in which leaves and nodes differ. The second argument is the direction. -/
structure Lvl (C : Type) where
  /-- the canonical present paths of ordered midpoints (one depth of `paths`) -/
  sweep : Block C → Bool → List Mid → Steps (List Path)
  /-- the canonical snapshot path (`old_path`) -/
  old : Block C → Bool → Ask → Steps Path
  /-- for ordered pairs of paths, given by their boundaries: is (present − snapshot) certified to be constant between the two paths in
  every child? (`check` in `compare`, for one of the two families) -/
  certs : Block C → Bool → List (List ℕ × List ℕ) → Steps (List Bool)

variable {C B : Type}

/-! ### Bisection -/

def spanMid (s : ℕ × ℕ) : ℕ := (s.1 + s.2) / 2

/-- The midpoint of a span with its neighbours. -/
def midOf (asks : Array Ask) (res : Array Path) (s : ℕ × ℕ) : Mid :=
  ⟨asks.getD (spanMid s) default, if s.1 = 0 then none else some (res.getD (s.1 - 1) default).bd,
    if s.2 + 1 < asks.size then some (res.getD (s.2 + 1) default).bd else none⟩

/-- What is left of the spans without their midpoints. -/
def nextSpans : List (ℕ × ℕ) → Steps (List (ℕ × ℕ))
  | [] => do tick; return []
  | s :: ss => do
    tick
    let r ← nextSpans ss
    let r' := if spanMid s < s.2 then (spanMid s + 1, s.2) :: r else r
    return if s.1 < spanMid s then (s.1, spanMid s - 1) :: r' else r'

/-- Write the paths of the midpoints. -/
def writeMids : List (ℕ × ℕ) → List Path → Array Path → Steps (Array Path)
  | s :: ss, p :: ps, res => do
    tick
    let r ← writeA res (spanMid s) p
    writeMids ss ps r
  | _, _, res => do tick; return res

/-- `fuel` depths of the bisection. -/
def pathGo (V : Lvl C) (b : Block C) (rev : Bool) (asks : Array Ask) : ℕ → List (ℕ × ℕ) → Array Path → Steps (Array Path)
  | 0, _, res => do tick; return res
  | fuel + 1, spans, res => do
    tick
    if spans.isEmpty then return res
    else
      let ms ← mapL (midOf asks res) spans
      let ps ← V.sweep b rev ms
      let res' ← writeMids spans ps res
      let next ← nextSpans spans
      pathGo V b rev asks fuel next res'

/-- The canonical present paths of an ordered list of asks. (`paths`, for a block with edits) -/
def paths (V : Lvl C) (b : Block C) (rev : Bool) (asks : List Ask) : Steps (List Path) := do
  tick
  if asks.isEmpty then return []
  else
    let A ← toArrayL asks
    let r0 ← replicateL A.size (default : Path)
    let R ← toArrayL r0
    let k ← log2S A.size
    let res ← pathGo V b rev A (k + 1) [(0, A.size - 1)] R
    cellsA res default A.size []

/-! ### One depth at a node -/

/-- The first boundary of a neighbour, or the end `e` of the grid. -/
def nbHead (e : ℕ) : Option (List ℕ) → ℕ
  | some (t :: _) => t
  | _ => e

def nbTail : Option (List ℕ) → Option (List ℕ)
  | some (_ :: l) => some l
  | o => o

/-- A midpoint at a boundary: its row `lo, …, hi` there, the runs of (present − snapshot prefix score) on the row **in the
coordinates of the opposite direction**, and the later boundaries of the neighbours. -/
structure Lane where
  ask : Ask
  lb : Option (List ℕ)
  rb : Option (List ℕ)
  lo : ℕ
  hi : ℕ
  runs : List Run

def laneStart (n : ℕ) (m : Mid) : Lane := ⟨m.ask, nbTail m.lb, nbTail m.rb, m.ask.x, m.ask.x, [⟨n - m.ask.x, n - m.ask.x, 0⟩]⟩

/-- The row at the next boundary: between the neighbours, not before the start, not behind the box; at the last boundary inside
the box. (`domain`) -/
def laneRow (n : ℕ) (last : Bool) (L : Lane) : ℕ × ℕ :=
  let lo := max (nbHead 0 L.lb) L.ask.x
  (if last then max lo L.ask.job.box.z0 else lo, min (nbHead n L.rb) L.ask.job.box.z1)

/-- The request to the next child, in the opposite direction: from the next row to the present one. (`layer`) -/
def laneReq (n : ℕ) (last : Bool) (L : Lane) : Req :=
  let r := laneRow n last L
  ⟨⟨n - r.2, n - r.1, n - L.hi, n - L.lo⟩, n - L.ask.x, L.runs⟩

def laneNext (n : ℕ) (last : Bool) (p : Lane × List Run) : Lane :=
  let r := laneRow n last p.1
  ⟨p.1.ask, nbTail p.1.lb, nbTail p.1.rb, r.1, r.2, p.2⟩

/-- The best end over the runs of (present − snapshot), in forward coordinates and any order. (`choose`) -/
def choose (S : Split) (a : Ask) : List Run → Steps (Option (ℤ × ℕ))
  | [] => do tick; return none
  | r :: rs => do
    tick
    let p ← a.job.best S a.x r.lo r.hi
    let q ← choose S a rs
    return better (p.map fun p => (p.1 + r.val, p.2)) q

/-- At the last boundary. -/
def laneEnd (n : ℕ) (S : Split) (L : Lane) : Steps Path := do
  tick
  let rs ← mapL (Run.flip n) L.runs
  let p ← choose S L.ask rs
  let q := p.getD (0, L.ask.job.box.z1)
  return ⟨q.1, [q.2]⟩

def headD0 : List ℕ → ℕ
  | [] => 0
  | t :: _ => t

/-- Carry the lanes across the remaining children, choose the ends, and come back with the boundaries. `S`: the selector of the node
itself. The lanes are in **descending** order, which is the ascending order of the opposite direction. (the two loops over `t` in
`paths`; here also the first child is asked on the way back, and answers `x`) -/
def sweepGo (O : Ops B) (n : ℕ) (S : Split) (rev : Bool) : List B → List Lane → Steps (List Path)
  | [], ls => do tick; traverseL (laneEnd n S) ls
  | c :: cs, ls => do
    tick
    let last := cs.isEmpty
    let qs ← mapL (laneReq n last) ls
    let got ← O.profiles c (!rev) qs
    let lg ← zipL ls got
    let ls' ← mapL (laneNext n last) lg
    let ps ← sweepGo O n S rev cs ls'
    let qp ← zipL qs ps
    let inputs ← mapL (fun t : Req × Path => (t.1, n - headD0 t.2.bd)) qp
    let back ← O.points c (!rev) inputs
    let pb ← zipL ps back
    mapL (fun t : Path × (ℤ × ℕ) => (⟨t.1.score, (n - t.2.2) :: t.1.bd⟩ : Path)) pb

def nodeSweep (O : Ops B) (n : ℕ) (b : Node B) (rev : Bool) (ms : List Mid) : Steps (List Path) := do
  tick
  let kids ← kidsD b rev
  let md ← revL ms
  let ls ← mapL (laneStart n) md
  let ps ← sweepGo O n (b.selD rev) rev kids ls
  revL ps

/-- The boundaries `1, …, k` of the snapshot path from `x` that ends in `z`; the list holds the children `1, …, k − 1`. -/
def oldGo (O : Ops B) (n : ℕ) (rev : Bool) (x z : ℕ) : List B → Steps (List ℕ)
  | [] => do tick; return [z]
  | c :: cs => do
    tick
    let r ← oldGo O n rev x z cs
    let a := n - headD0 r
    let p ← O.join c (!rev) a (n - x) a (n - x)
    return (n - p.2) :: r

/-- (`old_path`) -/
def nodeOld (O : Ops B) (n : ℕ) (b : Node B) (rev : Bool) (a : Ask) : Steps Path := do
  tick
  let p ← a.job.top (b.selD rev) a.x
  let kids ← kidsD b rev
  let r ← oldGo O n rev a.x p.2 (match kids with | [] => [] | _ :: cs => cs)
  return ⟨p.1, a.x :: r⟩

/-! ### One depth at a leaf -/

/-- Present minus snapshot at a leaf. -/
def leafDiff (b : Leaf) (rev : Bool) (x z : ℕ) : Steps ℤ := do
  tick
  let u ← kerAt (liveD b rev) x z
  let v ← kerAt (b.kerD rev) x z
  return u - v

/-- A gap only gains and an old point only loses, so the difference is monotone in the end. (`if(!p.k())` in `paths`) -/
def leafMid (n : ℕ) (b : Leaf) (rev : Bool) (m : Mid) : Steps Path := do
  tick
  let r := laneRow n true (laneStart n m)
  let rs ← monoRuns (leafDiff b rev m.ask.x) (r.2 + 1 - r.1) r.1 (r.2 + 1)
  let p ← choose (b.selD rev) m.ask rs
  let q := p.getD (0, m.ask.job.box.z1)
  return ⟨q.1, [m.ask.x, q.2]⟩

def leafSweep (n : ℕ) (b : Leaf) (rev : Bool) (ms : List Mid) : Steps (List Path) := do
  tick
  traverseL (leafMid n b rev) ms

def leafOld (b : Leaf) (rev : Bool) (a : Ask) : Steps Path := do
  tick
  let p ← a.job.top (b.selD rev) a.x
  return ⟨p.1, [a.x, p.2]⟩

end RangeLIS.Corridor.Alg
