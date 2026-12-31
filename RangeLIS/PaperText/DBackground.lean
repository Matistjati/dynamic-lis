import Mathlib

/-!
# `lem:background` (Section "Every single assignment: copies in the background")

One block, written as a program on the numbers that the lemma is about.  A *piece* of the job is the build that was
ordered, or a logged event; it has a real number of steps and a number of *units* that the text charges for it.
The steps of a piece are arbitrary, up to the bounds of the text: `G(M+1)` for a build, `G` for an external event,
`G(S+⌊M/S⌋)` for a local event.  A round does `b` steps (the budget, `b ≥ G`) of the first unfinished piece, or
fewer if it ends.
-/

namespace RangeLIS.PaperText.Background

/-- What a piece of work of a job is. -/
inductive Kind | build | ext | loc
  deriving DecidableEq

/-- A piece of work of the job: the steps and the units that are left. -/
structure Piece where
  kind : Kind
  steps : ℕ
  units : ℕ

/-- One block. -/
structure Block where
  /-- the unfinished pieces of the job: the build, then the log, the next piece first -/
  queue : List Piece
  /-- local events since the last order -/
  count : ℕ
  /-- local events that the present copy has seen -/
  present : ℕ
  /-- local events that the new copy (the one of the job) has done -/
  fresh : ℕ

/-- An event at the block.  `w` is the number of steps that the job will need for it on its own copy.  At a local
event `w'` is the number of steps of the next build, in case that one is ordered now. -/
inductive Event
  | ext (w : ℕ)
  | loc (w w' : ℕ)

variable (b S M : ℕ)

/-- `q = ⌊S/2⌋`. -/
def qq : ℕ := S / 2
/-- `V = S + ⌊M/S⌋`, the units of a logged local event. -/
def VV : ℕ := S + M / S
/-- `X = ⌊(M+1)/q⌋ + 1`. -/
def XX : ℕ := (M + 1) / qq S + 1

/-- `Round`: `b` steps of the first unfinished piece, or fewer if it ends. -/
def round (B : Block) : Block :=
  match B.queue with
  | [] => B
  | p :: l =>
      if p.steps ≤ b then
        { B with queue := l, fresh := B.fresh + if p.kind = Kind.loc then 1 else 0 }
      else { B with queue := { p with steps := p.steps - b, units := p.units - 1 } :: l }

/-- The job is told to build the next copy: its queue is this build alone, `M+1` units. -/
def order (w' : ℕ) (present : ℕ) : Block := ⟨[⟨Kind.build, w', M + 1⟩], 0, present, 0⟩

/-- The block after the rounds of an event and before the test "is it the `q`-th one since the last order?". -/
def paid (B : Block) : Event → Block
  | .ext w => round b { B with queue := B.queue ++ [⟨Kind.ext, w, 1⟩] }
  | .loc w _ => (round b)^[VV S M + XX S M]
      { B with queue := B.queue ++ [⟨Kind.loc, w, VV S M⟩], count := B.count + 1, present := B.present + 1 }

/-- One event, by the procedure of the text. -/
def event (B : Block) (e : Event) : Block :=
  match e with
  | .ext w => paid b S M B (.ext w)
  | .loc w w' =>
      let B' := paid b S M B (.loc w w')
      if B'.count = qq S then order M w' B'.fresh else B'

/-- `R`: "the number of units that a job has left". -/
def units (B : Block) : ℕ := (B.queue.map Piece.units).sum

/-- The bounds of Theorem "One block" for the steps, with the number `G`. -/
def Allowed (G : ℕ) : Event → Prop
  | .ext w => w ≤ G
  | .loc w w' => w ≤ G * VV S M ∧ w' ≤ G * (M + 1)

/-- The block after preprocessing (the first copy is built, the second one is ordered) and a list of events. -/
def after (w₀ : ℕ) (l : List Event) : Block := l.foldl (event b S M) (order M w₀ 0)

end RangeLIS.PaperText.Background
