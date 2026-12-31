import RangeLIS.Curve.Basic

/-!
# T4 and T5: regions, generations, lives between two dates (definitions only)

**Paper:** `lem:regions`, `lem:dates`.

Source: T4 "Regions and generations" and T5 "Assembling the two dates".

| words of the text | here |
|---|---|
| pairs of height labels `d ≤ x ≤ j ≤ e` | two integers `x`, `j`; `Box.Owns b x j`: the pair is in `b` and `x ≤ j` |
| "An internal node `[l, h]` with children `[l, μ-1]` and `[μ, h]` owns the crossing `[l, μ-1] × [μ, h]`" | `cross l h`, `μ = half l h + 1` |
| "A leaf owns its triangle" | `tri l h`: as a box `[l, h] × [l, h]`, of which only the pairs `x ≤ j` count |
| "Partition the triangle by a dyadic tree" | `Parts d e L`: `L` are the regions of one such tree |
| "The point span of either owner is `(l, h]`" | `Box.Sees b y`: `b.r₁ < y ≤ b.c₂` |
| "A **generation** is the life of one crossing or one leaf triangle with its fixed internal partition into terms" | `Gen`: name, region, birth, terms; `Gen.Cut` |
| "A crossing renews just itself. A triangle renews or splits into a crossing and descendant regions. Once split it never merges" | `Renew` |
| "It closes at its own quota, independently of ancestors or descendants"; "only the path containing that point in its span sees the event" | `Event`: at an event any generation that sees it may close; the others stay.  When it closes is left open, so every rule for the quotas is covered |
| "At time `s` use the state **after** preparing any new generation" | `History.V s`; the event `s` is `History.y s`, and it belongs to the generations of `V (s - 1)` |
| "The old one also has a final state including the event at `s`" | `History.Ends g v`: `g` is in `V (v-1)`, not in `V v`; its last state is `T v` |
| "`k` equal to the number of local events in `(u, t]`" | `t - u`: every date is one local event |
| "events on their spans between those dates" | `History.count b u t` |

`T s x j` is the raw score of the pair at the date `s`.  What is known about it is `History.Good.event`: "A physical update changes [it] by a signed unit" mask "by paper 2, event-mask", and the mask has only pairs with `x < y ≤ j`.  So a pair `x ≥ j` never changes; nothing has to be excluded.

**Both dates.**  A list of boxes comes from the paths at `u` or from those at `t`.  All definitions and statements are about *any* ordered list, so they hold for each of the two.  All tests of both lists are made with the regions of the lives in `(u, t]`, and among these are the retired regions of the partition **at `u`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat Boxed)

/-! ### Boxes of pairs -/

/-- The feasible pair `(x, j)` belongs to `b`. -/
def Box.Owns (b : Box) (x j : ℤ) : Prop := b.Has x j ∧ x ≤ j

/-- A point of height `y` is in the span of `b`: it can change a score of `b`. -/
def Box.Sees (b : Box) (y : ℤ) : Prop := b.r₁ < y ∧ y ≤ b.c₂

/-- A projected box: "boxes given by ordered pairs of feasible diagonal corners" `(r₁, c₁)` and `(r₂, c₂)`. -/
def Box.Proper (b : Box) : Prop := (b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) ∧ b.r₁ ≤ b.c₁ ∧ b.r₂ ≤ b.c₂

/-- `b` is contained in `D`. -/
def Box.Within (b D : Box) : Prop := (D.r₁ ≤ b.r₁ ∧ b.r₂ ≤ D.r₂) ∧ D.c₁ ≤ b.c₁ ∧ b.c₂ ≤ D.c₂

/-- `b` meets `D`, by the projections on the two axes. -/
def Box.Meets (b D : Box) : Prop := (b.r₁ ≤ D.r₂ ∧ D.r₁ ≤ b.r₂) ∧ b.c₁ ≤ D.c₂ ∧ D.c₁ ≤ b.c₂

/-- "meeting without containment". -/
def Box.Straddles (b D : Box) : Prop := b.Meets D ∧ ¬ b.Within D

instance (b : Box) (x j : ℤ) : Decidable (b.Has x j) := by unfold Box.Has; infer_instance
instance (b : Box) (x j : ℤ) : Decidable (b.Owns x j) := by unfold Box.Owns; infer_instance
instance (b : Box) (y : ℤ) : Decidable (b.Sees y) := by unfold Box.Sees; infer_instance
instance (b D : Box) : Decidable (b.Within D) := by unfold Box.Within; infer_instance
instance (b D : Box) : Decidable (b.Meets D) := by unfold Box.Meets; infer_instance
instance (b D : Box) : Decidable (b.Straddles D) := by unfold Box.Straddles; infer_instance

/-! ### Regions: one dyadic tree -/

/-- The last label of the first child of `[l, h]`. -/
def half (l h : ℤ) : ℤ := (l + h) / 2

def tri (l h : ℤ) : Box := ⟨l, h, l, h⟩

def cross (l h : ℤ) : Box := ⟨l, half l h, half l h + 1, h⟩

/-- `L` are the regions of a dyadic tree on the labels `l … h`: triangles at the leaves, crossings at the other nodes. -/
inductive Parts : ℤ → ℤ → List Box → Prop
  | leaf {l h : ℤ} : l ≤ h → Parts l h [tri l h]
  | node {l h : ℤ} {A B : List Box} : l < h → Parts l (half l h) A → Parts (half l h + 1) h B → Parts l h (cross l h :: (A ++ B))

/-- What may come after a region: itself, or, for a triangle, "a crossing and descendant regions". -/
inductive Renew : Box → List Box → Prop
  | same (r : Box) : Renew r [r]
  | split {l h : ℤ} {R : List Box} : Parts l h R → Renew (tri l h) R

/-! ### Generations -/

/-- A term of the internal partition of a generation, high or ordinary. -/
structure Term where
  name : ℕ
  dom : Box

structure Gen where
  name : ℕ
  dom : Box
  birth : ℕ
  terms : List Term

/-- The first date at which `g` serves the interval from `u` on: `u`, or its birth. -/
def Gen.first (g : Gen) (u : ℕ) : ℕ := max u g.birth

/-- "its fixed internal partition into terms"; at most `w` of them see one height ("only polylogarithmically many terms see it"). -/
structure Gen.Cut (g : Gen) (w : ℕ) : Prop where
  /-- "Empty cells … require no program": a term has two feasible corners -/
  proper : ∀ C ∈ g.terms, C.dom.Proper
  sub : ∀ C ∈ g.terms, ∀ x j, C.dom.Owns x j → g.dom.Owns x j
  one : ∀ x j, g.dom.Owns x j → g.terms.countP (fun C => decide (C.dom.Owns x j)) = 1
  few : ∀ y, g.terms.countP (fun C => decide (C.dom.Sees y)) ≤ w

/-- One event of height `y` at the date `s`: from the active generations before it to those after it.  A generation that sees it may close, and then new ones take over its region. -/
inductive Event (y : ℤ) (s : ℕ) : List Gen → List Gen → Prop
  | nil : Event y s [] []
  | stay (g : Gen) {A B : List Gen} : Event y s A B → Event y s (g :: A) (g :: B)
  | stop (g : Gen) {R A B : List Gen} : g.dom.Sees y → Renew g.dom (R.map Gen.dom) → (∀ r ∈ R, r.birth = s) → Event y s A B → Event y s (g :: A) (R ++ B)

/-- A group: a fixed slab over the labels `d … e` with its own stream of events `y 1, y 2, …`, the active generations `V s` and the raw scores `T s` after `s` events. -/
structure History where
  d : ℤ
  e : ℤ
  y : ℕ → ℤ
  V : ℕ → List Gen
  T : ℕ → Mat

/-- The rules of T4.  `w` bounds the terms of one generation that see one height. -/
structure History.Good (G : History) (w : ℕ) : Prop where
  start : Parts G.d G.e ((G.V 0).map Gen.dom)
  born : ∀ g ∈ G.V 0, g.birth = 0
  turn : ∀ s, Event (G.y (s + 1)) (s + 1) (G.V s) (G.V (s + 1))
  cut : ∀ s, ∀ g ∈ G.V s, g.Cut w
  /-- "its then current generation identifiers" -/
  names : ∀ s s', ∀ g ∈ G.V s, ∀ g' ∈ G.V s', g.name = g'.name → g = g'
  terms : ∀ s s', ∀ g ∈ G.V s, ∀ g' ∈ G.V s', ∀ C ∈ g.terms, ∀ C' ∈ g'.terms, C.name = C'.name → g = g' ∧ C = C'
  /-- one event: one more or one less on a mask, only at pairs `x < y ≤ j` -/
  event : ∀ s, ∃ A : ℤ → ℤ → Prop, Boxed A ∧ (∀ x j, A x j → x < G.y (s + 1) ∧ G.y (s + 1) ≤ j) ∧
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ x j, (A x j → G.T (s + 1) x j = G.T s x j + e) ∧ (¬ A x j → G.T (s + 1) x j = G.T s x j)

namespace History

variable (G : History)

/-- The generation `g` closes at the date `v`: it is active before the event `v` and not after it. -/
def Ends (g : Gen) (v : ℕ) : Prop := ∃ s, v = s + 1 ∧ g ∈ G.V s ∧ g ∉ G.V v

/-- The number of events of `(u, t]` in the span of `b`. -/
def count (b : Box) (u t : ℕ) : ℕ := (List.range' (u + 1) (t - u)).countP fun s => decide (b.Sees (G.y s))

open Classical in
/-- The generations touched in `(u, t]`: active just before an event of `(u, t]` that they see. -/
noncomputable def lives (u t : ℕ) : Finset Gen :=
  (Finset.Ico u t).biUnion fun s => ((G.V s).filter fun g => decide (g.dom.Sees (G.y (s + 1)))).toFinset

open Classical in
/-- The last date at which `g` serves the interval up to `t`: `t` itself, or the date at which it closes. -/
noncomputable def last (g : Gen) (t : ℕ) : ℕ := if g ∈ G.V t then t else sInf {v | G.Ends g v}

/-- "a retired original region": the owner of the pair at `u` closes by `t`. -/
def Lost (u t : ℕ) (x j : ℤ) : Prop := ∃ g ∈ G.V u, g.dom.Owns x j ∧ g ∉ G.V t

open Classical in
/-- The part of the difference `T t - T u` that lies in retired original regions. -/
noncomputable def lost (u t : ℕ) : Mat := fun x j => if G.Lost u t x j then G.T t x j - G.T u x j else 0

/-- `Σ P_C` over the terms `C` in use at the date `s` that are touched in `(u, t]`. -/
def used (P : Term → ℕ) (u t s : ℕ) : ℕ :=
  ((G.V s).map fun g => ((g.terms.filter fun C => decide (0 < G.count C.dom u t)).map P).sum).sum

/-- The number of levels of the dyadic tree: `⌈log₂ (e - d + 1)⌉ + 1`. -/
def levels : ℕ := Nat.clog 2 (G.e - G.d + 1).toNat + 1

end History

end RangeLIS.Curve
