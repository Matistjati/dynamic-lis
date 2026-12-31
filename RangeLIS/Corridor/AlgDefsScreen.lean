module

public import RangeLIS.Corridor.AlgDefsPaths

/-!
# The algorithm, counted (4): certificates and screening

The difference (present − snapshot) of a block is constant on a box if
1. in every child it is constant between the two present corner paths, and also between the two snapshot corner paths (`certs`);
2. it has the same value at (first start, first end) and (last start, last end) (`agree`);
3. if the present and the snapshot corridor miss each other at some boundary: also at the two other corners (`corner`).
Stage 3 is necessary: the old words `[4,1], [], [10,5,6]` with `2,3,7,8,9` inserted into the second one pass 1 and 2 on the
box `{0,1} × {9,10}`, and the difference has the values 3, 4, 2, 3 there. `Tests/Corridor.lean` has this case.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

variable {C B : Type}

/-! ### The children between two paths -/

/-- The box between two paths in the next child. (`project`) -/
def boxOf : List ℕ × List ℕ → Box
  | (x0 :: z0 :: _, x1 :: z1 :: _) => ⟨x0, x1, z0, z1⟩
  | _ => ⟨0, 0, 0, 0⟩

def tail2 (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (match p.1 with | [] => [] | _ :: l => l, match p.2 with | [] => [] | _ :: l => l)

/-- Screen the boxes between the pairs of paths, child by child. -/
def certGo (O : Ops B) (rev : Bool) : List B → List ((List ℕ × List ℕ) × Bool) → Steps (List Bool)
  | [], ts => do tick; mapL Prod.snd ts
  | c :: cs, ts => do
    tick
    let bs ← mapL (fun t => boxOf t.1) ts
    let vs ← O.screen c rev bs
    let tv ← zipL ts vs
    let ts' ← mapL (fun t : ((List ℕ × List ℕ) × Bool) × Option ℤ => (tail2 t.1.1, t.1.2 && t.2.isSome)) tv
    certGo O rev cs ts'

def nodeCerts (O : Ops B) (b : Node B) (rev : Bool) (ps : List (List ℕ × List ℕ)) : Steps (List Bool) := do
  tick
  let kids ← kidsD b rev
  let ts ← mapL (fun p => (p, true)) ps
  certGo O rev kids ts

/-- A box at a leaf: the farthest and the nearest pair (a pair on the diagonal if the intervals meet) have the same
difference. (`simple`) -/
def leafBox (b : Leaf) (rev : Bool) (q : Box) : Steps (Option ℤ) := do
  tick
  let far ← leafDiff b rev q.x0 q.z1
  if q.x1 ≤ q.z0 then
    let near ← leafDiff b rev q.x1 q.z0
    return if near = far then some near else none
  else return if (0 : ℤ) = far then some 0 else none

def leafCerts (b : Leaf) (rev : Bool) (ps : List (List ℕ × List ℕ)) : Steps (List Bool) := do
  tick
  traverseL (fun p => do let v ← leafBox b rev (boxOf p); return v.isSome) ps

/-! ### Two pairs of corner paths -/

/-- The present and the snapshot paths from the two extreme starts of a box. (`Endpoints`, for one box) -/
structure Pane where
  now0 : Path
  now1 : Path
  old0 : Path
  old1 : Path

/-- Two neighbouring asks make one pane. -/
def pair4 : List Path → List Path → Steps (List Pane)
  | p :: p' :: ps, q :: q' :: qs => do
    tick
    let r ← pair4 ps qs
    return ⟨p, p', q, q'⟩ :: r
  | _, _ => do tick; return []

/-- The asks hold the first and the last start of every box, box after box. (`endpoint_paths`) -/
def panes (V : Lvl C) (b : Block C) (rev : Bool) (asks : List Ask) : Steps (List Pane) := do
  tick
  let now ← paths V b rev asks
  let old ← traverseL (V.old b rev) asks
  pair4 now old

/-- Stages 1 and 2 for a pane whose two families are certified (`c`). -/
def verdict (t : Pane × (Bool × Bool)) : Option ℤ :=
  let d := t.1.now0.score - t.1.old0.score
  if t.2.1 = true ∧ t.2.2 = true ∧ t.1.now1.score - t.1.old1.score = d then some d else none

/-- Stages 1 and 2. For weighted boxes this is the whole test. (`compare` with `full = nullptr`) -/
def agree (V : Lvl C) (b : Block C) (rev : Bool) (ps : List Pane) : Steps (List (Option ℤ)) := do
  tick
  let now ← mapL (fun p : Pane => (p.now0.bd, p.now1.bd)) ps
  let old ← mapL (fun p : Pane => (p.old0.bd, p.old1.bd)) ps
  let u ← V.certs b rev now
  let v ← V.certs b rev old
  let uv ← zipL u v
  let pv ← zipL ps uv
  mapL verdict pv

/-- Do the corridors `p, …, p'` and `q, …, q'` miss each other at some boundary? (`apart`) -/
def missS : List ℕ → List ℕ → List ℕ → List ℕ → Steps Bool
  | p :: ps, p' :: ps', q :: qs, q' :: qs' => do
    tick
    if min p' q' < max p q then return true else missS ps ps' qs qs'
  | _, _, _, _ => do tick; return false

/-- A box under test: the answer so far, and whether its corridors miss each other. -/
structure Trial where
  box : Box
  ans : Option ℤ
  apart : Bool

def trialOf (t : Box × (Pane × Option ℤ)) : Steps Trial := do
  tick
  let m ← missS t.2.1.now0.bd t.2.1.now1.bd t.2.1.old0.bd t.2.1.old1.bd
  return ⟨t.1, t.2.2, m⟩

/-- The other two corners: (first start, last end) or (last start, first end). -/
def cornerOf (q : Box) (far : Bool) : ℕ × ℕ := if far then (q.x0, q.z1) else (q.x1, q.z0)

def Trial.open (t : Trial) : Bool := t.apart && t.ans.isSome

/-- The asks for a corner of the open boxes. -/
def cornerAsks (far : Bool) : List Trial → Steps (List Ask)
  | [] => do tick; return []
  | t :: ts => do
    tick
    let r ← cornerAsks far ts
    let c := cornerOf t.box far
    return if t.open then ⟨pairJob c.1 c.2, c.1⟩ :: r else r

/-- Compare the scores at that corner with the answers. `K`: the snapshot kernel. -/
def cornerFix (K : Ker) (far : Bool) : List Trial → List Path → Steps (List Trial)
  | [], _ => do tick; return []
  | t :: ts, ps => do
    tick
    if t.open then
      match ps with
      | [] => return []
      | p :: ps' =>
        let c := cornerOf t.box far
        let v ← kerAt K c.1 c.2
        let r ← cornerFix K far ts ps'
        return (if t.ans.getD 0 = p.score - v then t else { t with ans := none }) :: r
    else
      let r ← cornerFix K far ts ps
      return t :: r

/-- Stage 3 for one corner. (one round of the last loop of `compare`) -/
def corner (V : Lvl C) (b : Block C) (rev far : Bool) (ts : List Trial) : Steps (List Trial) := do
  tick
  let asks ← cornerAsks far ts
  let ps ← paths V b rev asks
  cornerFix (b.kerD rev) far ts ps

/-- The asks for the first pair and the last pair of every box. -/
def boxAsks : List Box → Steps (List Ask)
  | [] => do tick; return []
  | q :: qs => do
    tick
    let r ← boxAsks qs
    return ⟨pairJob q.x0 q.z0, q.x0⟩ :: ⟨pairJob q.x1 q.z1, q.x1⟩ :: r

/-- All stages for a list of ordered boxes. (`test`) -/
def test (V : Lvl C) (b : Block C) (rev : Bool) (qs : List Box) : Steps (List (Option ℤ)) := do
  tick
  let asks ← boxAsks qs
  let ps ← panes V b rev asks
  let vs ← agree V b rev ps
  let pv ← zipL ps vs
  let qv ← zipL qs pv
  let t0 ← traverseL trialOf qv
  let t1 ← corner V b rev true t0
  let t2 ← corner V b rev false t1
  mapL Trial.ans t2

/-! ### Screening a long batch by its hulls -/

/-- The hull of the boxes `s.1, …, s.2`. -/
def hullOf (A : Array Box) (s : ℕ × ℕ) : Box :=
  let u := A.getD s.1 ⟨0, 0, 0, 0⟩
  let v := A.getD s.2 ⟨0, 0, 0, 0⟩
  ⟨u.x0, v.x1, u.z0, v.z1⟩

/-- Write `x` into `cnt` cells from `i` on. -/
def writeSpan {α : Type} (x : α) : ℕ → ℕ → Array α → Steps (Array α)
  | 0, _, a => do tick; return a
  | cnt + 1, i, a => do
    tick
    let a' ← writeA a i x
    writeSpan x cnt (i + 1) a'

/-- Write the answers of the certified spans. -/
def writeSpans : List ((ℕ × ℕ) × Option ℤ) → Array (Option ℤ) → Steps (Array (Option ℤ))
  | [], a => do tick; return a
  | (s, some c) :: l, a => do
    tick
    let a' ← writeSpan (some c) (s.2 + 1 - s.1) s.1 a
    writeSpans l a'
  | (_, none) :: l, a => do tick; writeSpans l a

/-- The halves of the undecided spans with more than one box. -/
def halves : List ((ℕ × ℕ) × Option ℤ) → Steps (List (ℕ × ℕ))
  | [] => do tick; return []
  | (s, v) :: l => do
    tick
    let r ← halves l
    return if v.isNone = true ∧ s.1 < s.2 then (s.1, spanMid s) :: (spanMid s + 1, s.2) :: r else r

/-- `fuel` depths. `tst`: the test for a list of ordered boxes. -/
def screenGo (tst : List Box → Steps (List (Option ℤ))) (A : Array Box) :
    ℕ → List (ℕ × ℕ) → Array (Option ℤ) → Steps (Array (Option ℤ))
  | 0, _, ans => do tick; return ans
  | fuel + 1, spans, ans => do
    tick
    if spans.isEmpty then return ans
    else
      let hs ← mapL (hullOf A) spans
      let vs ← tst hs
      let sv ← zipL spans vs
      let ans' ← writeSpans sv ans
      let next ← halves sv
      screenGo tst A fuel next ans'

/-- Screen ordered boxes with the test `tst`; a block without edits is constant everywhere. (`screen`) -/
def screenWith (tst : List Box → Steps (List (Option ℤ))) (d : ℕ) (qs : List Box) : Steps (List (Option ℤ)) := do
  tick
  if d = 0 ∨ qs.isEmpty = true then mapL (fun _ => some 0) qs
  else
    let A ← toArrayL qs
    let l0 ← replicateL A.size (none : Option ℤ)
    let a0 ← toArrayL l0
    let k ← log2S A.size
    let ans ← screenGo tst A (k + 2) [(0, A.size - 1)] a0
    cellsA ans none A.size []

def nodeScreen (V : Lvl (List B)) (b : Node B) (rev : Bool) (qs : List Box) : Steps (List (Option ℤ)) :=
  screenWith (test V b rev) b.d qs

def leafScreen (b : Leaf) (rev : Bool) (qs : List Box) : Steps (List (Option ℤ)) := do
  tick
  if b.d = 0 then mapL (fun _ => some 0) qs else traverseL (leafBox b rev) qs

end RangeLIS.Corridor.Alg
