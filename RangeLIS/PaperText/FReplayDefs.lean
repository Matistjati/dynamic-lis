import RangeLIS.PaperText.FArt

/-!
# Low rectangles (a section of an earlier version of the text): the two routes, the procedures `Save` and `LowQuery`

A low rectangle of the outer partition has the starts `[x₁,x₂]`, the ends `[z₁,z₂]` and `μ = x₂+1 = z₁`.  Dates are the
events since the start of the epoch.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- What is given: the grid `(X,n)`, the rectangle, the sizes `S`, `G`, and the divisions of both routes. -/
structure LowData where
  X : ℤ
  n : ℤ
  x₁ : ℤ
  μ : ℤ
  z₂ : ℤ
  S : ℕ
  G : ℕ
  pathF : List (ℤ × ℤ)
  pathB : List (ℤ × ℤ)

namespace LowData
variable (D : LowData)

/-- "The *forward* route has the range `[x₁,z₂]` and the source `(0,x₁)`." -/
def fwd : RouteData 1 := ⟨D.x₁, D.z₂, D.X, D.S, fun _ => (0, D.x₁), fun _ => D.pathF⟩

/-- "The *backward* route lies in the turned grid.  It has the range that belongs to the heights `[x₁,μ]`, and its
source is the turned vertex `(X,μ)`." -/
def bwd : RouteData 1 := ⟨D.n - D.μ, D.n - D.x₁, D.X, D.S, fun _ => turnV D.X D.n (D.X, D.μ), fun _ => D.pathB⟩

/-- `1 ≤ G ≤ S/2`, the rectangle is not empty, and the pieces cover the slots `1,…,X`. -/
structure Ok (D : LowData) : Prop where
  gap : 1 ≤ D.G ∧ 2 * D.G ≤ D.S
  starts : D.x₁ < D.μ
  ends : D.μ ≤ D.z₂
  slots : 0 < D.X
  pathsF : PathOk D.S D.X 0 D.pathF
  pathsB : PathOk D.S D.X 0 D.pathB

end LowData

/-- What is kept: the points, both routes, the saved states with their numbers, and the log: "the interval and the sign
of the change of `q`, or that there was none, and the ticket of the forward route". -/
structure LowSt where
  P : Finset Pt
  f : RouteSt 1
  b : RouteSt 1
  saved : List (ℤ × List (ℤ → ℤ))
  log : List (Finset ℤ × ℤ × Ticket)

namespace LowData
variable (D : LowData) {Q : ℕ} (χ : Fin Q → ℕ)

/-- The function `q` "at any time we know": the profile of the backward route at its last cut. -/
def q (st : LowSt) (s : ℤ) : ℤ := if s ≤ D.μ then st.b.last 0 (D.n - s) else 0

/-- "for each drop `x` of `q` in `(x₁,μ)`, in increasing order". -/
def drops (st : LowSt) : List ℤ := ((Ioo D.x₁ D.μ).filter fun x => D.q st x = D.q st (x - 1) - 1).sort (· ≤ ·)

/-- The loop of `Save`: "send a wave of `-1` on `[x₁,x-1]` through the state; save the new state with the number `x`". -/
def saveLoop (birth : ℤ × ℤ → Finset Pt) (P : Finset Pt) : List (ℤ → ℤ) → List ℤ → List (ℤ × List (ℤ → ℤ))
  | _, [] => []
  | vs, x :: xs =>
    let vs' := (wave χ D.x₁ P (-1) (D.fwd.chain birth 0 vs) (Icc D.x₁ (x - 1))).1.map Prod.snd
    (x, vs') :: saveLoop birth P vs' xs

/-- First line of `Save`: "build every piece of the forward route again that has had at least `S/2` events since its
birth". -/
def renew (st : LowSt) : RouteSt 1 :=
  { st.f with
    birth := fun L => if D.S ≤ 2 * st.f.age L then st.P else st.f.birth L
    age := fun L => if D.S ≤ 2 * st.f.age L then 0 else st.f.age L
    built := fun L => if D.S ≤ 2 * st.f.age L then st.f.built L + 1 else st.f.built L }

/-- The procedure `Save`.  "start with the state for `ω_{x₁} = 0`, and save it with the number `x₁`: the state of the
route itself". -/
def save (st : LowSt) : LowSt :=
  { st with
    f := D.renew st
    saved := (D.x₁, st.f.store 0) :: D.saveLoop χ (D.renew st).birth st.P (st.f.store 0) (D.drops st)
    log := [] }

/-- The start of the epoch: both routes are built, and `Save`. -/
def start (P₀ : Finset Pt) : LowSt :=
  D.save χ ⟨P₀, D.fwd.start P₀, D.bwd.start (turn D.X D.n P₀), [], []⟩

/-- "The interval … of the change of `q`, or that there was none": it is returned by the backward route.  An event with a
height outside `(x₁,μ]` does not change `q`. -/
def qChange (st : LowSt) (e : Ev) : Finset ℤ :=
  if D.bwd.inRange (e.turn D.X D.n) then (D.bwd.work χ st.b (e.turn D.X D.n) 0).2.1.image fun z => D.n - z else ∅

/-- One event.  "After each event in the span we first change both routes.  Then we write into the log …  After `G` events
we save again."  Events outside the span only change the points. -/
def step (st : LowSt) (e : Ev) : LowSt :=
  let f := D.fwd.step χ st.f e
  let b := D.bwd.step χ st.b (e.turn D.X D.n)
  if D.fwd.inRange e then
    let st' : LowSt := ⟨e.app st.P, f, b, st.saved, st.log ++ [(D.qChange χ st e, e.sgn, e.ticket st.P)]⟩
    if st.log.length + 1 = D.G then D.save χ st' else st'
  else ⟨e.app st.P, f, b, st.saved, st.log⟩

/-- After a sequence of events since the start of the epoch. -/
def run (st : LowSt) (es : List Ev) : LowSt := es.foldl (D.step χ) st

/-- "the state saved with the greatest number `≤ x`"; the numbers in the list increase, so it is the last such one. -/
def pick (x : ℤ) : List (ℤ → ℤ) → List (ℤ × List (ℤ → ℤ)) → List (ℤ → ℤ)
  | vs, [] => vs
  | vs, (y, vs') :: l => if y ≤ x then pick x vs' l else pick x vs l

/-- "the change of `ω_x`" when `q` changes by `τ` on the interval `I`, from Lemma `lem:input-change`. -/
def artChange (x : ℤ) (I : Finset ℤ) (τ : ℤ) : Finset ℤ × ℤ :=
  if I = ∅ ∨ x < lo I then (∅, τ) else if x ≤ hi I then (Icc D.x₁ (lo I - 1), τ) else (I, -τ)

/-- The loop of `LowQuery`, with the number of piece operations. -/
def replay (birth : ℤ × ℤ → Finset Pt) (x : ℤ) : List (ℤ → ℤ) → List (Finset ℤ × ℤ × Ticket) → List (ℤ → ℤ) × ℕ
  | vs, [] => (vs, 0)
  | vs, (I, τ, t) :: log =>
    let r₁ := wave χ D.x₁ t.old (D.artChange x I τ).2 (D.fwd.chain birth 0 vs) (D.artChange x I τ).1
    let r₂ := event χ D.x₁ t r₁.1
    let r := replay birth x (r₂.1.map Prod.snd) log
    (r.1, r₁.2.2 + r₂.2.2 + r.2)

/-- "return the output of piece `g` in `Σ` at `z`". -/
def outputAt (P : Finset Pt) (z : ℤ) : Chain → WithBot ℤ
  | [] => ⊥
  | [(pc, ω)] => pc.read χ P D.x₁ ω z
  | _ :: x :: C => outputAt P z (x :: C)

/-- The procedure `LowQuery(x,z)`. -/
def query (st : LowSt) (x z : ℤ) : WithBot ℤ × ℕ :=
  let r := D.replay χ st.f.birth x (pick x [] st.saved) st.log
  (D.outputAt χ st.P z (D.fwd.chain st.f.birth 0 r.1), r.2)

/-- "all high rectangles of the pieces of *both* routes were good at all dates since the start of the epoch": at each date
the copies that are in use are good for the points of this date, and the copies that receive an event are good also
for the points after it. -/
def AllGood : LowSt → List Ev → Prop
  | st, [] => D.fwd.GoodAt χ st.f st.P ∧ D.bwd.GoodAt χ st.b st.b.P
  | st, e :: es => D.fwd.GoodAt χ st.f st.P ∧ D.bwd.GoodAt χ st.b st.b.P ∧
      (D.fwd.inRange e → D.fwd.GoodAt χ st.f (e.app st.P)) ∧
      (D.bwd.inRange (e.turn D.X D.n) → D.bwd.GoodAt χ st.b ((e.turn D.X D.n).app st.b.P)) ∧
      AllGood (D.step χ st e) es

end LowData
end RangeLIS.PaperText.Below
