module

public import RangeLIS.CubeSpace.SizeLife
public import RangeLIS.CubeOuter.SizeAsk
public import RangeLIS.Headline.CubeSpace
public meta import RangeLIS.CubeSpace.SizeLife
public meta import RangeLIS.CubeOuter.SizeAsk
public meta import RangeLIS.Headline.CubeSpace

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open CubeBlock

variable {B C A V : ℤ} {E J : ℕ} (hV : B < V)

theorem not_le_big {B V : ℤ} (hV : B < V) : ¬ |V| ≤ B := fun h => absurd (h.trans_lt hV) (not_lt.2 (le_abs_self V))

/-! ### The outer state -/

section outer
variable {W : Space.State (Slow.Chain BlockT)}
include hV

/-- The clock. -/
example (h : (W.age : ℤ) = V) : ¬ state B C A E J W := fun w => by have : (W.age : ℤ) ≤ B := w.2.2.2.2.2.2; omega

/-- A logged position, a logged value, and one in the array of the log. -/
example {x : ℕ} (hx : (x : ℤ) = V) (h : (x, 0) ∈ W.log) : ¬ state B C A E J W := fun w => by have := (w.2.2.2.2.1 _ h).1; change (x : ℤ) ≤ B at this; omega

example (h : (0, V) ∈ W.log) : ¬ state B C A E J W := fun w => not_le_big hV (w.2.2.2.2.1 _ h).2

example (h : (0, V) ∈ W.ring) : ¬ state B C A E J W := fun w => not_le_big hV (w.2.2.2.2.2.1 _ h).2

/-- A value in the array for which the next structure is made; and in the array that its job will give. -/
example {j : RangeLIS.Corridor.Later (Slow.Chain BlockT × Arr)} {a : Arr} {l : List DirectLIS.Op} (h : W.next = .making j a l) (ha : some V ∈ a) :
    ¬ state B C A E J W := fun w => by
  have n : next B C A E W.next := w.2.2.2.1
  rw [h] at n; exact not_le_big hV (n.2.1 _ ha)

example {j : RangeLIS.Corridor.Later (Slow.Chain BlockT × Arr)} {a : Arr} {l : List DirectLIS.Op} (h : W.next = .making j a l) (ha : some V ∈ j.result.2) :
    ¬ state B C A E J W := fun w => by
  have n : next B C A E W.next := w.2.2.2.1
  rw [h] at n; exact not_le_big hV (n.1.2 _ ha)

omit hV in
/-- The two budgets. -/
example (h : J < W.budget) : ¬ state B C A E J W := fun w => absurd w.2.1 (not_le.2 h)

omit hV in
example (h : E < W.serve.E) : ¬ state B C A E J W := fun w => absurd w.2.2.1.2.1 (not_le.2 h)

omit hV in
/-- A structure that is refused is noticed, the one that answers and the next one. -/
example (h : ¬ chain B C A E W.serve) : ¬ state B C A E J W := fun w => h w.2.2.1

omit hV in
example {g : Slow.Chain BlockT} {a : Arr} (h : W.next = .running g a) (hg : ¬ chain B C A E g) : ¬ state B C A E J W := fun w => by
  have n : next B C A E W.next := w.2.2.2.1
  rw [h] at n; exact hg n.1

end outer

/-! ### The chain of blocks -/

section middle
variable {g : Slow.Chain BlockT} {sl : Slow.Slot BlockT}
include hV

/-- The size in a node of a tree of tails, and a tail. -/
example {s : ℕ} {l r : Ordnode ℤ} {y : ℤ} (hs : (s : ℤ) = V) (h : .node s l y r ∈ g.tails) : ¬ chain B C A E g := fun w => by
  have : (s : ℤ) ≤ B := (w.2.2.2.1 _ h).1; omega

example {s : ℕ} {l r : Ordnode ℤ} (h : .node s l V r ∈ g.tails) : ¬ chain B C A E g := fun w => not_le_big hV (w.2.2.2.1 _ h).2.2.1

/-- The number of events, and a logged event of a job, in both lists. -/
example (h : some sl ∈ g.slots) (hs : (sl.seen : ℤ) = V) : ¬ chain B C A E g := fun w => by
  have : (sl.seen : ℤ) ≤ B := (w.2.2.2.2 _ h sl rfl).2.2.1; omega

example {t : Ordnode ℤ} {x : ℕ} {add : Bool} (h : some sl ∈ g.slots) (hs : .inner t x V add ∈ sl.job.back) : ¬ chain B C A E g := fun w =>
  not_le_big hV ((w.2.2.2.2 _ h sl rfl).2.2.2.2 _ hs).2.2

example {t t' : Ordnode ℤ} {add : Bool} (h : some sl ∈ g.slots) (hs : .outer t t' ⟨V, none⟩ add ∈ sl.job.now.result.rest) : ¬ chain B C A E g := fun w =>
  not_le_big hV ((w.2.2.2.2 _ h sl rfl).2.2.2.1.2 _ hs).2.2.1

/-- The end of a window of a room, in the copy that answers; a pivot, and a mark in a row tree of a layer, in the copy of the job. -/
example {Q : O5.Row (Layer LegT RowTree) (ShortPart ShortT RowTree)} {ρ : Room (Layer LegT RowTree) (ShortPart ShortT RowTree)} (h : some sl ∈ g.slots)
    (hQ : Q ∈ sl.st) (hρ : Q.tree = .leaf ρ) (hw : ρ.win.b = some V) : ¬ chain B C A E g := fun w => by
  have t := ((w.2.2.2.2 _ h sl rfl).1 Q hQ).2.2
  rw [hρ] at t; have := t.1.2.1; rw [hw] at this; exact not_le_big hV this

example {Q : O5.Row (Layer LegT RowTree) (ShortPart ShortT RowTree)} {ρ : Room (Layer LegT RowTree) (ShortPart ShortT RowTree)} {L : Layer LegT RowTree}
    (h : some sl ∈ g.slots) (hQ : Q ∈ sl.job.now.result.st) (hρ : Q.tree = .leaf ρ) (hL : L ∈ ρ.layers) (hp : (0, V) ∈ L.front.ps) :
    ¬ chain B C A E g := fun w => by
  have t := ((w.2.2.2.2 _ h sl rfl).2.2.2.1.1 Q hQ).2.2
  rw [hρ] at t; exact not_le_big hV ((t.2.2 L hL).1.2.1 _ hp).2

example {Q : O5.Row (Layer LegT RowTree) (ShortPart ShortT RowTree)} {ρ : Room (Layer LegT RowTree) (ShortPart ShortT RowTree)} {L : Layer LegT RowTree}
    {l r : RowTree} (h : some sl ∈ g.slots) (hQ : Q ∈ sl.job.now.result.st) (hρ : Q.tree = .leaf ρ) (hL : L ∈ ρ.layers)
    (hp : L.t2 = .node 0 0 (some V) none l r) : ¬ chain B C A E g := fun w => by
  have t := ((w.2.2.2.2 _ h sl rfl).2.2.2.1.1 Q hQ).2.2
  rw [hρ] at t; have := (t.2.2 L hL).2.2.2.2.2.2; rw [hp] at this; exact not_le_big hV this.2.2.1

end middle

/-! ### Inside the leg and short indices -/

section inner
variable (hC : C < V) (hA : A < V) {Q : O5.Row (Layer LegT RowTree) (ShortPart ShortT RowTree)} {ρ : Room (Layer LegT RowTree) (ShortPart ShortT RowTree)}
  {s : BlockT}

include hC in
/-- A point in the source of the legs that go down, of a leg index of the block. -/
example {L : Layer LegT RowTree} (hQ : Q ∈ s) (hρ : Q.tree = .leaf ρ) (hL : L ∈ ρ.layers) (h : (V, 0) ∈ L.front.legs.dn.env.src) : ¬ block B C A s := fun w => by
  have t := (w Q hQ).2.2
  rw [hρ] at t; exact not_le_big hC ((t.2.2 L hL).1.1.2.2.1.2.2.2.1 _ h).1

include hA in
/-- A sum in a kernel of the strip of a short index. -/
example {L : ShortPart ShortT RowTree} {K : K6.Kers CellSum} {a b : K6.Tree CellSum} {l r : K3.Tr (K3.Tr ℤ)} {l' r' : K3.Tr ℤ} (hQ : Q ∈ s)
    (hρ : Q.tree = .leaf ρ) (hL : ρ.short = some L) (h : L.s.strip.tree = .node K a b) (hK : K.bq.t = .node (.node V l' r') l r) : ¬ block B C A s := fun w => by
  have t := (w Q hQ).2.2
  rw [hρ] at t
  have u := (t.2.1 L hL).1.2.2.2.2.2.2
  rw [h] at u
  have := u.1.2.2.1.2.2.1
  rw [hK] at this; exact not_le_big hA this.1.1

end inner

end DynLIS.CubeOuter.Words
