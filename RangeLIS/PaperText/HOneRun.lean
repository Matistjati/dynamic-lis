import RangeLIS.PaperText.HOneBuild
import RangeLIS.PaperText.HDates
import RangeLIS.PaperText.FLibPiece

/-!
# The structure of one level, for any slab, any range of heights and any `M` (a section of an earlier version of the text, "The structure with one level")

The program: `leafStartQ`, `oneEventT`, `leafAskQ`.  They know only the slab, the range of heights, `S`, the random numbers and a bound `n` for all sizes (the record `q`).
`oneEventT false` is the program of the leaves in the whole algorithm (`leafEventQ`, see `oneEvent_leaf`).  `oneEventT true` also makes a new search tree by slots when everything is built again.  The tree of these programs keeps an empty place for a point that has disappeared;
with a new tree after every `S` events it never has more than `3S²` places, for any number of events.  In a leaf there are at most `E ≤ S²` events, and then the old tree is small enough.

* `OneGiven`: what `lem:one-level` supposes.  `partAt r`: the partition that is made at the date `r`.
* `OneAt`: the invariant, with the steps that are paid in advance.
* `one_start`, `one_event`, `one_ask`: the three operations.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Piece (Spot Setup Turns Keep Imported Covered)
open RangeLIS.BelowHalf.Frame (noInk)
open DynLIS.CubeOuter (Price lg)

variable {σs σl τ : Type}

/-! ### The program -/

section
variable (K : BelowHalf.Piece.Inner σs σl) (O : PickOps σl τ)

/-- An event.  "After every `S` events we build all of this again. For this the present points are also kept in a search tree by slots … An event changes this tree in `Õ(1)` time."  `fresh`: the tree is made again, too. -/
def oneEventT (fresh : Bool) (y : LeafQ σs σl τ) (z : Point) (up : Bool) : Steps (LeafQ σs σl τ) := do
  tick
  let P ← y.pts.put z up
  if y.age + 1 < y.q.T then
    let x ← nestEdit K O y.q y.x z up
    return ⟨y.q, x, P, y.age + 1⟩
  else
    let Z ← P.list
    let x ← nestNew K O y.q Z
    let P ← (if fresh then Shelf.fill y.q.x₀ y.q.x₁ Z else pure P)
    return ⟨y.q, x, P, 0⟩

/-- The program of the leaves. -/
theorem oneEvent_leaf (y : LeafQ σs σl τ) (z : Point) (up : Bool) : (oneEventT K O false y z up).val = (leafEventQ K O y z up).val ∧ (oneEventT K O false y z up).cost = (leafEventQ K O y z up).cost := by
  simp only [oneEventT, leafEventQ, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure, Bool.false_eq_true, if_false, Nat.add_zero]
  exact ⟨trivial, trivial⟩

/-- **The first `k` events**, one after the other, from the state `y`.  Its steps are exactly those of these events. -/
def oneDays (fresh : Bool) (y : LeafQ σs σl τ) (es : List Ev) : ℕ → Steps (LeafQ σs σl τ)
  | 0 => return y
  | k + 1 => do
    let y ← oneDays fresh y es k
    match es[k]? with
    | none => return y
    | some e => oneEventT K O fresh y e.c e.ins
end

/-! ### What is given -/

/-- **What `lem:one-level` supposes**, but for the good rectangles: "Let a slab and a range of heights be given, and let `M ≥ S` be a number with `M ≤ 2S²`. Suppose that at all dates there are at most `M` points in the slab with heights in the range".
The slab is `(a,b]`, the range `[xm,xp]`; `P₀` are the points at the beginning, `es` the events in the slab and the range; `n` bounds the coordinates and sizes. -/
structure OneGiven (a b xm xp : ℤ) (S M n : ℕ) (P₀ : Finset Pt) (es : List Ev) : Prop where
  size : 1 ≤ S ∧ S ≤ n
  room : S ≤ M ∧ M ≤ 2 * S ^ 2
  slab : a ≤ b ∧ b - a ≤ n
  range : 0 ≤ xm ∧ xm ≤ xp ∧ xp ≤ n
  one : OneEach P₀
  run : OkRun P₀ es
  box : ∀ e ∈ es, e.InBox a b xm xp
  few : ∀ k ≤ es.length, (btw (runEv P₀ (es.take k)) (a, xm) (b, xp)).card ≤ M

/-- The partition with `P = V = S` that is made at the date `r`, for the points of this date. -/
def partAt (a b xm xp : ℤ) (S : ℕ) (P₀ : Finset Pt) (es : List Ev) (r : ℕ) : Piece := ⟨a, b, xm, xp, runEv P₀ (es.take r), S⟩

variable {a b xm xp : ℤ} {S M n Q : ℕ} {P₀ : Finset Pt} {es : List Ev} {χ : Fin Q → ℕ} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS PB R : Price} {k r : ℕ}

/-- The slab as the program gets it; no inputs. -/
def oneSpot (n : ℕ) (χ : Fin Q → ℕ) (a b xm xp : ℤ) (S : ℕ) : Spot := (⟨a, b, xm, xp, ∅, S⟩ : Piece).spot n 0 χ

/-- What is given to the inner partition when it is built at the date `r`. -/
noncomputable def oneSet (n : ℕ) (χ : Fin Q → ℕ) (a b xm xp : ℤ) (S : ℕ) (P₀ : Finset Pt) (es : List Ev) (r : ℕ) : Setup :=
  ⟨oneSpot n χ a b xm xp S, (partAt a b xm xp S P₀ es r).list (runEv P₀ (es.take r)), noInk (oneSpot n χ a b xm xp S), 0⟩

namespace OneGiven
variable (h : OneGiven a b xm xp S M n P₀ es)
include h

theorem ones (k : ℕ) : OneEach (runEv P₀ (es.take k)) := (okRun_take h.run k).1.one h.one

theorem valid (hr : r ≤ es.length) : (partAt a b xm xp S P₀ es r).Valid := ⟨h.slab.1, h.range.2.1, h.size.1, h.ones r, (h.few r hr).trans h.room.2⟩

theorem setup (hr : r ≤ es.length) : (oneSet n χ a b xm xp S P₀ es r).Good :=
  Piece.setup_good (h.valid hr) (h.ones r) (K := 0) (κ := 0) (I := noInk (oneSpot n χ a b xm xp S))
    ⟨Nat.zero_le _, h.size.2, h.slab.2, h.range.1, h.range.2.2, fun i h1 h2 => absurd h1 (by push_cast at h2; omega), fun i i' h1 h2 h3 => absurd h1 (by push_cast at h3; omega), fun i s h1 h2 => absurd h1 (by push_cast at h2; omega),
      fun i i' s s' h1 h2 h3 => absurd h1 (by push_cast at h3; omega), fun i s h1 h2 => absurd h1 (by push_cast at h2; omega), fun i h1 h2 => absurd h1 (by push_cast at h2; omega)⟩

theorem holds (r k : ℕ) : (oneSpot n χ a b xm xp S).Holds ((partAt a b xm xp S P₀ es r).list (runEv P₀ (es.take k))) := Piece.holds (pc := partAt a b xm xp S P₀ es r) (h.ones k) h.range.1 h.range.2.2

theorem length_le (hk : k ≤ es.length) : ((partAt a b xm xp S P₀ es r).list (runEv P₀ (es.take k))).length ≤ M := by
  unfold Piece.list; rw [pl_length]; exact h.few k hk

/-- "since the rectangle is good, some layer hits the pair" -/
theorem cert (hr : r ≤ es.length) (g : (partAt a b xm xp S P₀ es r).Good χ (runEv P₀ (es.take k))) :
    Covered (oneSpot n χ a b xm xp S) ((partAt a b xm xp S P₀ es r).list (runEv P₀ (es.take r))) ((partAt a b xm xp S P₀ es r).list (runEv P₀ (es.take k))) :=
  Piece.covered (n := n) (K := 0) (h.valid hr) (h.ones r) (h.ones k) g

theorem turns (hk : k < es.length) : Turns es[k].ins es[k].c ((partAt a b xm xp S P₀ es r).list (runEv P₀ (es.take k))) ((partAt a b xm xp S P₀ es r).list (runEv P₀ (es.take (k + 1)))) := by
  rw [runEv_take hk]
  exact Piece.turns (pc := partAt a b xm xp S P₀ es r) (h.ones k) ((okRun_take h.run k).2 hk) (h.box _ (List.getElem_mem hk))

end OneGiven

/-! ### The invariant -/

/-- How many places the search tree by slots may have at the date `k`. -/
def places (fresh : Bool) (S k : ℕ) : ℕ := 2 * S ^ 2 + if fresh then k % S else k

/-- **The state `y` is right at the date `k`**; the last build was at the date `S⌊k/S⌋`.  `φ`: the steps that are paid in advance: those of the selectors, and `vS` for each event since the last build. -/
def OneAt (V : Keep σs σl) (inv : RowInvQ σl τ) (K : BelowHalf.Piece.Inner σs σl) (PL R : Price) (χ : Fin Q → ℕ) (n : ℕ) (a b xm xp : ℤ) (S : ℕ) (P₀ : Finset Pt) (es : List Ev) (fresh : Bool) (v k : ℕ) (y : LeafQ σs σl τ) (φ : ℕ) : Prop :=
  (y.q = oneSpot n χ a b xm xp S ∧ y.age = k % S) ∧
  (∃ j ≤ places fresh S k, y.pts.Is n a b ((partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take k))) j) ∧
  ∃ φ₁, NestAt K V inv PL R (oneSet n χ a b xm xp S P₀ es (S * (k / S))) y.x ((partAt a b xm xp S P₀ es 0).list (runEv P₀ (es.take k))) (k % S) φ₁ ∧ φ = φ₁ + k % S * (v * S)

/-! ### Dates -/

theorem date_next (h : k % S + 1 < S) : (k + 1) / S = k / S ∧ (k + 1) % S = k % S + 1 := by
  have hS : 0 < S := by omega
  have e := Nat.div_add_mod k S
  have e' : k + 1 = (k % S + 1) + S * (k / S) := by omega
  constructor
  · rw [e', Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [e', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem date_new (h : k % S + 1 = S) : S * ((k + 1) / S) = k + 1 ∧ (k + 1) % S = 0 := by
  have e := Nat.div_add_mod k S
  have m : (k + 1) % S = 0 := by
    rw [show k + 1 = S * (k / S + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
  exact ⟨by have := Nat.div_add_mod (k + 1) S; omega, m⟩

end RangeLIS.PaperText.Below.Trade
