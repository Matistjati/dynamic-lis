import RangeLIS.Short.LeafDefs
import Tests.Short.ClockTest

/-!
# A cost check of the leaf unit that can fail

Counted runs of the real program `leafOf innerT` with small numbers (`M = 2`, high terms from `S = 4 … 8`).  Each command is compared with a bound of its own, made from the lines of the program:
* **event** (`eventB`): one event on the triangle of paper 2; one walk to the terms that see the height; and for each of *these* terms three look-ups, one step of the score with its rectangles, and one index for the rectangles of this event;
* **finish** (`finishB`): for each term with an event in the period, and for no other one, one index for its rectangles since the last save;
* **renew**: nothing.
Which terms are concerned, the bound finds by itself, from the heights of all terms.
**Prices of library calls are measured, not fitted**: `triEventT` and `cellEventT` (they have their own checks with paper 2), a look-up in a table, and `rectsT` for one rectangle.  So this file checks what the short proof adds: the numbers of calls and the lengths of lists.

The mutants are in `LeafCostMutants.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf.CostTest

open Steps
open RangeLIS.PaperText.Below (Ev innerT)
open RangeLIS.Curve (rectsT)
open RangeLIS.Curve.Little (Kit Site Cell Item cellEventT triEventT itemsT)
open RangeLIS.BelowHalf (incidentS)

variable {σs σl : Type}

def lg (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- An index of `N` rectangles with rows `r₀ … r₁` and columns `c₀ … c₁`: the price of none, `N` times what one more costs, and for each of the `8 N` entries of the three sweeps a merge sort (`12 lg + 18`) and a table with `lg` levels. -/
def indexB (r₀ r₁ c₀ c₁ : ℤ) (N : ℕ) : ℕ :=
  let none := (rectsT r₀ r₁ c₀ c₁ []).cost
  none + N * ((rectsT r₀ r₁ c₀ c₁ [(⟨r₀, r₁, c₀, c₁⟩, 1)]).cost - none) + 8 * N * (15 * lg (4 * N) + 18)

/-- All terms. -/
def terms (s : St σs σl) : List Item := (itemsT s.tri.part []).val

/-- The accumulators of a term with their boxes: one for an ordinary term, two for each layer of a high one. -/
def accs (s : St σs σl) (e : Item) : List ((ℤ × ℤ × ℤ × ℤ) × Acc) := match (s.gaps.get e.id).val with
  | some (.ord a) => [((e.term.l, e.term.h, e.term.v, e.term.w), a)]
  | some (.high l) =>
    let ps : List ℤ := match (s.tri.cells.get e.id).val with
      | some (.high c) => c.lays.map fun l : Curve.Little.Lay => (l.ps.size : ℤ)
      | _ => []
    (ps.zip l).flatMap fun x => [((e.term.l, e.term.h, 1, x.1), x.2.1), ((1, x.1, e.term.v, e.term.w), x.2.2)]
  | none => []

/-- A look-up or a change of a table of the terms. -/
def lookB (s : St σs σl) (j : ℕ) : ℕ := max (s.tri.cells.get j).cost (max (s.gaps.get j).cost (match (s.gaps₀.get j).val with | some g => (s.gaps.put j g).cost | none => (s.gaps.put j (.ord Acc.none)).cost))

/-- One term that sees the event; `s`, `t`: the states before and after it (of the real program).  For each accumulator: the new rectangles are written, indexed, and put in front of the old ones.  An ordinary term finds its products by one step of its score; their ends are sorted, and they are put into a mask, which is a second index.  A high term has its intervals already. -/
def termEventB (K : Kit σs σl) (v : Ev) (D : ℕ) (s t : St σs σl) (e : Item) : ℕ :=
  let old := accs s e
  let (step, f) := match (s.tri.cells.get e.id).val with
    | some (.ord o) => ((cellEventT K s.q D v.ins v.c (.ord o)).cost, 2)
    | _ => (0, 1)
  1 + 4 * lookB s e.id + step + (((accs t e).zipIdx).map fun x =>
    let N := x.1.2.rects.length - ((old[x.2]?).map fun a => a.2.rects.length).getD 0
    f * indexB x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 N + 6 * (N + 3) + 4).sum + 4

/-- Does a term see one of the heights. -/
def sees (e : Item) (hs : List ℤ) : Bool := hs.any fun h => decide (e.term.l < h ∧ h ≤ e.term.w)

def eventB (K : Kit σs σl) (v : Ev) (D : ℕ) (s t : St σs σl) : ℕ :=
  (triEventT K s.q D v.ins v.c s.tri).cost + (incidentS v.c.2 s.tri.part).cost + 1 + (((terms s).filter fun e => sees e [v.c.2]).map (termEventB K v D s t)).sum

/-- `hs`: the heights of the events of the period. -/
def finishB (hs : List ℤ) (s : St σs σl) : ℕ :=
  1 + (((terms s).filter fun e => sees e hs).map fun e => 1 + 3 * lookB s e.id + 2 + ((accs s e).map fun a => indexB a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.rects.length + 1).sum).sum

def bound (K : Kit σs σl) (s t : St σs σl) (hs : List ℤ) (D : ℕ) : Cmd → ℕ
  | .event v => eventB K v D s t
  | .finish => finishB hs s
  | .renew => 0

/-! ### Runs -/

def site (S : ℕ) (G : Given) : Site := { siteOf G with S := S, M := 2, η := 100 }

/-- Almost increasing points: so there are crossings, low rectangles and high terms. -/
def near (n : ℕ) : List PaperText.Below.Pt := (List.range n).map fun i : ℕ => (((i + 1 : ℕ) : ℤ), (((if i % 5 = 1 then i + 1 else if i % 5 = 2 then i - 1 else i) + 1 : ℕ) : ℤ))

structure Bill where
  cmds : ℕ := 0
  refused : ℕ := 0
  worst : ℕ := 0
  /-- largest share of the bound in percent -/
  share : ℕ := 0
  heard : ℕ := 0
  unheard : ℕ := 0
  rects : ℕ := 0
  high : ℕ := 0

def Bill.show (q : Bill) : String := s!"{q.cmds} commands, {q.refused} refused, worst excess {q.worst}, at most {q.share} % of the bound; terms that hear an event {q.heard}, that do not {q.unheard}; rectangles at saves {q.rects}, high terms among them {q.high}"

/-- More work after a command: the mutants. -/
abbrev More := ∀ {σs σl : Type}, Kit σs σl → St σs σl → Cmd → Steps Unit
def nothing : More := fun _ _ _ => return ()

/-- `len` events on random present points or free places near the diagonal, a save after each second one. -/
def bill (more : More) (S n len : ℕ) : Bill := Id.run do
  let P := (near n).filter fun c => c.1 % 6 ≠ 0
  let G : Given := ⟨⟨S, 16, 1⟩, ⟨n, n, ((List.range 4).map fun i => Clock.Test.rnd (i * 7 + 3) % 1000).toArray⟩, ⟨false, 0, n, 0, n, 0⟩, P, [], 0, 1, 0⟩
  let mut st := (birthT innerT (site S) G).val
  let mut hs : List ℤ := []
  let mut q : Bill := {}
  let mut D := 0
  for v in Clock.Test.events n n 0 len 11 P do
    D := D + 1
    for c in Cmd.event v :: if D % 2 = 0 then [.finish, .renew] else [] do
      if let .event v := c then
        hs := v.c.2 :: hs
        let a := ((terms st).filter fun e => sees e [v.c.2]).length
        q := { q with heard := q.heard + a, unheard := q.unheard + (terms st).length - a }
      if c.isFinish then
        let l := (terms st).filter fun e => sees e hs
        q := { q with rects := q.rects + ((l.flatMap (accs st)).map fun a => a.2.rects.length).sum, high := q.high + (l.filter fun e => e.term.kind.isHigh).length }
      let r₀ := st.act innerT D c
      let B := bound innerT st r₀.val hs D c
      let r : Steps _ := do
        let t ← r₀
        let _ ← more innerT t c
        return t
      q := { q with cmds := q.cmds + 1, refused := q.refused + (if r.cost ≤ B then 0 else 1), worst := max q.worst (r.cost - B), share := max q.share (100 * r.cost / (max B 1)) }
      st := r.val
      if c.isRenew then hs := []
  return q

def accept (l : List (ℕ × ℕ)) : IO Unit := do
  let qs := l.map fun x => bill nothing x.1 x.2 4
  for q in qs do IO.println s!"right: {q.show}"
  if qs.any fun q => q.refused ≠ 0 then throw (IO.userError "THE RIGHT PROGRAM IS REFUSED")
  if qs.any fun q => q.heard = 0 ∨ q.unheard = 0 ∨ q.rects = 0 then throw (IO.userError "A RUN IS VACUOUS")
  if qs.all fun q => q.high = 0 then throw (IO.userError "THERE ARE NO HIGH TERMS")

#eval accept [(4, 10), (6, 14)]

end RangeLIS.Short.Leaf.CostTest
