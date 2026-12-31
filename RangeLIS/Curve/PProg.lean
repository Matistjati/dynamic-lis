import RangeLIS.Curve.PDefs

/-!
# P3 and P4: the programs (definitions only)

**Paper:** `lem:frozen`, `lem:group-line`, `lem:row`.

`lineT`: one ordered list of lines through one group.  `rowT`: one ordered list of requests through a row.  `legT` (D4, "one name at a time"): one name on its whole line through its groups.
All three only see the services (`Desk`, `Crew`).  Every depth of a bisection is one call for one ordered list (`batchT` of `RDefs.lean`).

**`lineT`.**  A task is a piece `j₀ … j₁` of a requested exit interval, with the true and the frozen value and least winner at both ends, and the runs of the input that meet the true winners.  It is finished if it is one point or if
(1) one run `B` of the input has all true winners ("bisect only on a strict change, otherwise the run is fixed"); (2) both frozen winners are below, in, or above `B` ("Separate the three intervals by bisections on the least frozen optimizer"); (3) `G^t - Ĝ^t` is equal at both ends ("comparing endpoints and bisecting if different"); (4) the screen certifies `Ĝ^t - G^u`.
Otherwise it is halved.  **Difference from the text:** the text separates runs, three intervals and monotone pieces one after the other, and adds the frozen runs at the end; here one bisection does all of it.

**`rowT`.**  "Bisect the request list by index."  A block of requests knows the path of the last terminal of its left neighbour and that of the first terminal of its right neighbour, as heights at the cuts `0 … g`.  Where a name has not begun its path has its lower clip: "a missing lower path, also where that source has not begun, gives just the lower clip".
`passT` takes the middle requests of all blocks forward through the groups, on the prescribed intervals, and then back ("After reaching the last group, backtrack both terminal ends by P2 on the stored intervals").
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps

variable {ν : Type}

/-! ### A line through one group -/

/-- "`b` ordered requests `(i, I, J)`", with the runs of the input on `I = x₀ … x₁`; `J = j₀ … j₁`. -/
structure Ask where
  i : ℤ
  x₀ : ℤ
  x₁ : ℤ
  j₀ : ℤ
  j₁ : ℤ
  runs : List Piece

/-- A task: at the exits `j₀` and `j₁` the true value and least winner (`s₀`, `s₁`) and the frozen ones (`h₀`, `h₁`). -/
structure Span where
  i : ℤ
  j₀ : ℤ
  j₁ : ℤ
  s₀ : ℤ × ℤ
  s₁ : ℤ × ℤ
  h₀ : ℤ × ℤ
  h₁ : ℤ × ℤ
  runs : List Piece

def Span.box (s : Span) : Box := ⟨s.i, s.i, s.j₀, s.j₁⟩
def Span.mid (s : Span) : ℤ := (s.j₀ + s.j₁) / 2

/-- The runs that meet `w₀ … w₁`, with their whole length. -/
def meetT (w₀ w₁ : ℤ) (P : List Piece) : Steps (List Piece) := filterL (fun p => decide (p.1 ≤ w₁ ∧ w₀ ≤ p.2.1)) P

/-- Is `w` below, in or above the run? -/
def side (p : Piece) (w : ℤ) : ℤ := if w < p.1 then -1 else if w ≤ p.2.1 then 0 else 1

/-- The tests (1)–(4) of the header. -/
def Span.ready (s : Span) (t : Option ℤ) : Bool :=
  decide (s.j₀ = s.j₁) || (match s.runs with
    | [p] => decide (side p s.h₀.2 = side p s.h₁.2) && decide (s.s₀.1 - s.h₀.1 = s.s₁.1 - s.h₁.1) && t.isSome
    | _ => false)

def readyT : List Span → List (Option ℤ) → Steps (List (Span × Bool))
  | s :: L, t :: T => do
    tick
    let r ← readyT L T
    return (s, s.ready t) :: r
  | _, _ => do tick; return []

/-- The request of P2 at the exit `j` of a task: the site interval is the one between the known winners. -/
def Span.probeT (s : Span) (j : ℤ) : Steps Probe := do
  let P ← cutLowT s.s₁.2 s.runs
  let P' ← cutHighT s.s₀.2 P
  return ⟨s.i, j, s.s₀.2, s.s₁.2, P'⟩

/-- A finished task gives one piece, with the direct read of `G^u`; the others are split at the middle, with the new values and winners. -/
def turnsT (Q : Desk ν) : List (Span × Bool) → List (Hit ν) → List (Hit ν) → List (Hit ν) → List (Hit ν) → Steps (List (Turn Span (List Piece) Unit))
  | (s, true) :: L, V, V', U, U' => do
    tick
    let o ← Q.before s.i s.j₀
    let r ← turnsT Q L V V' U U'
    return .done [(s.j₀, s.j₁, s.s₀.1 - o)] :: r
  | (s, false) :: L, v :: V, v' :: V', u :: U, u' :: U' => do
    tick
    let P ← meetT s.s₀.2 v.site s.runs
    let P' ← meetT v'.site s.s₁.2 s.runs
    let r ← turnsT Q L V V' U U'
    return .split ⟨s.i, s.j₀, s.mid, s.s₀, v.pair, s.h₀, u.pair, P⟩ ⟨s.i, s.mid + 1, s.j₁, v'.pair, s.s₁, u'.pair, s.h₁, P'⟩ () :: r
  | _, _, _, _, _ => do tick; return []

/-- One depth: one screen, two lists of true points, two lists of frozen points. -/
def lineStepT (Q : Desk ν) (L : List Span) : Steps (List (Turn Span (List Piece) Unit)) := do
  let B ← mapL Span.box L
  let T ← Q.screen.test B
  let C ← readyT L T
  let X ← filterL (fun c : Span × Bool => !c.2) C
  let A ← traverseL (fun c : Span × Bool => c.1.probeT c.1.mid) X
  let V ← Q.points A
  let A' ← traverseL (fun c : Span × Bool => c.1.probeT (c.1.mid + 1)) X
  let V' ← Q.points A'
  let a ← mapL (fun c : Span × Bool => (c.1.i, c.1.mid)) X
  let U ← Q.frozen a
  let a' ← mapL (fun c : Span × Bool => (c.1.i, c.1.mid + 1)) X
  let U' ← Q.frozen a'
  turnsT Q C V V' U U'

/-- The first tasks: the whole exit intervals. -/
def spansT : List Ask → List (Hit ν) → List (Hit ν) → List (Hit ν) → List (Hit ν) → Steps (List Span)
  | q :: L, v :: V, v' :: V', u :: U, u' :: U' => do
    tick
    let P ← meetT v.site v'.site q.runs
    let r ← spansT L V V' U U'
    return ⟨q.i, q.j₀, q.j₁, v.pair, v'.pair, u.pair, u'.pair, P⟩ :: r
  | _, _, _, _, _ => do tick; return []

/--  For every request all runs of `G_i^t - G_i^u` on `J`.  `2 ^ d` is more than the length of the height axis. -/
def lineT (Q : Desk ν) (d : ℕ) (L : List Ask) : Steps (List (List Piece)) := do
  let A ← mapL (fun q : Ask => (⟨q.i, q.j₀, q.x₀, q.x₁, q.runs⟩ : Probe)) L
  let V ← Q.points A
  let A' ← mapL (fun q : Ask => (⟨q.i, q.j₁, q.x₀, q.x₁, q.runs⟩ : Probe)) L
  let V' ← Q.points A'
  let a ← mapL (fun q : Ask => (q.i, q.j₀)) L
  let U ← Q.frozen a
  let a' ← mapL (fun q : Ask => (q.i, q.j₁)) L
  let U' ← Q.frozen a'
  let S ← spansT L V V' U U'
  let R ← batchT (lineStepT Q) (fun _ => appendL) (d + 1) S
  traverseL mergeT R

/-! ### A list of requests through a row -/

/-- A request: the name `i` with its lower clip `l`, and the exit interval `j₀ … j₁` at the last cut. -/
structure Req where
  i : ℤ
  l : ℤ
  j₀ : ℤ
  j₁ : ℤ

/-- The answer: all runs of the change on `j₀ … j₁`, the heights at the cuts `0 … g` of the least path of `j₀` (`low`) and of `j₁` (`high`), and the notes of the `g` edges of these paths. -/
structure Way (ν : Type) where
  runs : List Piece
  low : List ℤ
  high : List ℤ
  lowN : List ν
  highN : List ν

/-- A middle request on its way.  `cuts`: the prescribed intervals from the current cut on; `runs`: the change of its profile on the first of them, `none` before the name has begun. -/
structure Mid where
  i : ℤ
  l : ℤ
  cuts : List (ℤ × ℤ)
  runs : Option (List Piece)

def Mid.here (m : Mid) : ℤ × ℤ := m.cuts.headD (0, 0)
def Mid.there (m : Mid) : ℤ × ℤ := m.cuts.tail.headD (0, 0)
def Mid.ask (m : Mid) : Ask := ⟨m.i, m.here.1, m.here.2, m.there.1, m.there.2, m.runs.getD []⟩

/-- "Bound the path height at each cut by the path from the last terminal of the solved left neighbour and that from the first terminal of the solved right neighbour. … Clip to the feasible suffix of the current name. … At the final cut prescribe `J` itself." -/
def cutsT (l : ℤ) (J : ℤ × ℤ) : List ℤ → List ℤ → Steps (List (ℤ × ℤ))
  | x :: X, y :: Y => do
    tick
    if X = [] then return [J]
    else
      let r ← cutsT l J X Y
      return (max l x, y) :: r
  | _, _ => do tick; return []

/-- The names that begin here take the answers of the initial solver, in order. -/
def fillT (a : ℤ) : List Mid → List (List Piece) → Steps (List Mid)
  | m :: M, A => do
    tick
    if a ≤ m.i ∧ m.runs.isNone then
      let r ← fillT a M A.tail
      return { m with runs := some (A.headD []) } :: r
    else
      let r ← fillT a M A
      return m :: r
  | [], _ => do tick; return []

/-- "Obtain the corrections on the first prescribed interval." -/
def beginT (C : Crew ν) (k : ℕ) (M : List Mid) : Steps (List Mid) := do
  let N ← filterL (fun m : Mid => decide (C.first k ≤ m.i) && m.runs.isNone) M
  let L ← mapL (fun m : Mid => (m.i, m.here.1, m.here.2)) N
  let A ← C.init k L
  fillT (C.first k) M A

/-- To the next cut; the names that have begun take the runs of their line. -/
def stepT : List Mid → List (List Piece) → Steps (List Mid)
  | m :: M, N => do
    tick
    if m.runs.isSome then
      let r ← stepT M N.tail
      return ⟨m.i, m.l, m.cuts.tail, some (N.headD [])⟩ :: r
    else
      let r ← stepT M N
      return ⟨m.i, m.l, m.cuts.tail, none⟩ :: r
  | [], _ => do tick; return []

/-- The requests of P2 of one backtrack: the height at the next cut, on the stored interval and runs. -/
def backAskT (up : Bool) : List Mid → List (Way ν) → Steps (List Probe)
  | m :: M, w :: W => do
    tick
    let r ← backAskT up M W
    match m.runs with
    | some P => return ⟨m.i, (if up then w.high else w.low).headD 0, m.here.1, m.here.2, P⟩ :: r
    | none => return r
  | _, _ => do tick; return []

/-- The heights at this cut and the notes of this group in front of the paths: the winner with its note, or the lower clip of a name that has not begun, without a note. -/
def backT [Inhabited ν] : List Mid → List (Way ν) → List (Hit ν) → List (Hit ν) → Steps (List (Way ν))
  | m :: M, w :: W, V, V' => do
    tick
    if m.runs.isSome then
      let r ← backT M W V.tail V'.tail
      return ⟨w.runs, (V.headD default).site :: w.low, (V'.headD default).site :: w.high, (V.headD default).note :: w.lowN, (V'.headD default).note :: w.highN⟩ :: r
    else
      let r ← backT M W V V'
      return ⟨w.runs, m.l :: w.low, m.l :: w.high, default :: w.lowN, default :: w.highN⟩ :: r
  | _, _, _, _ => do tick; return []

/-- **One depth**: the middle requests of all blocks through the groups `k, k+1, …` (`m` of them) and back. -/
def passT [Inhabited ν] (C : Crew ν) (d : ℕ) : ℕ → ℕ → List Mid → Steps (List (Way ν))
  | 0, k, M => do
    tick
    let M' ← beginT C k M
    mapL (fun m : Mid => (⟨m.runs.getD [], [m.here.1], [m.here.2], [], []⟩ : Way ν)) M'
  | m + 1, k, M => do
    tick
    let M' ← beginT C k M
    let A ← filterL (fun m : Mid => m.runs.isSome) M'
    let L ← mapL Mid.ask A
    let N ← lineT (C.desk k) d L
    let M'' ← stepT M' N
    let W ← passT C d m (k + 1) M''
    let B ← backAskT false M' W
    let V ← (C.desk k).points B
    let B' ← backAskT true M' W
    let V' ← (C.desk k).points B'
    backT M' W V V'

/-- A block of requests between two solved neighbours. -/
structure Block where
  reqs : List Req
  low : List ℤ
  high : List ℤ

/-- The middle request of a block, its prescribed intervals, and the two halves. -/
def halfT (b : Block) : Steps (Option (Mid × List Req × List Req)) := do
  let n ← lenL b.reqs
  let A ← takeL (n / 2) b.reqs
  let B ← dropL (n / 2) b.reqs
  match B with
  | [] => return none
  | q :: B' =>
    let c ← cutsT q.l (q.j₀, q.j₁) b.low b.high
    return some (⟨q.i, q.l, c, none⟩, A, B')

def somesT {α : Type} : List (Option α) → Steps (List α)
  | [] => do tick; return []
  | none :: L => do tick; somesT L
  | some a :: L => do
    tick
    let r ← somesT L
    return a :: r

/-- "This gives the bounding paths for the next depth." -/
def blockTurnT : List Block → List (Option (Mid × List Req × List Req)) → List (Way ν) → Steps (List (Turn Block (List (Way ν)) (Way ν)))
  | b :: L, some h :: H, w :: W => do
    tick
    let r ← blockTurnT L H W
    return .split ⟨h.2.1, b.low, w.low⟩ ⟨h.2.2, w.high, b.high⟩ w :: r
  | _ :: L, none :: H, W => do
    tick
    let r ← blockTurnT L H W
    return .done [] :: r
  | _, _, _ => do tick; return []

/--  `g` groups; `2 ^ d` is more than the length of the height axis, `2 ^ h` more than the number of requests. -/
def rowT [Inhabited ν] (C : Crew ν) (g d h : ℕ) (L : List Req) : Steps (List (Way ν)) := do
  let lo ← replicateL (g + 1) C.d
  let hi ← replicateL (g + 1) C.e
  let A ← batchT (fun B => do
    let H ← traverseL halfT B
    let X ← somesT H
    let M ← mapL Prod.fst X
    let W ← passT C d g 0 M
    blockTurnT B H W) (fun w b b' => appendL b (w :: b')) (h + 1) [⟨L, lo, hi⟩]
  return A.headD []

/-! ### One name on its whole line (D4, "One adoption") -/

/-- "For each source follow its route, starting at its own vertex.  Use P3 on the full feasible line at each group, one name at a time.  At each step coalesce the received difference."  Returned: the changes at all cuts of the route. -/
def legT (d : ℕ) (i l e : ℤ) : List (Desk ν) → List Piece → Steps (List (List Piece))
  | [], P => do tick; return [P]
  | Q :: Qs, P => do
    tick
    let N ← lineT Q d [⟨i, l, e, l, e, P⟩]
    let r ← legT d i l e Qs (N.headD [])
    return P :: r

end RangeLIS.Curve.Pass
