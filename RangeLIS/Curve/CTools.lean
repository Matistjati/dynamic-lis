import RangeLIS.Curve.GDesk
import RangeLIS.Curve.WCDefs

/-!
# The composition: the list of its programs (types only)

**Paper:** `thm:levels`.

`Tools` is **the named list of the programs of a step**: one structure for each kind of object, no proofs in it.  `CMake.lean` composes them to one explicit `Step`, `compose T B`; `CSense.lean` gives its meaning.  With all fields given, `Φ` is a closed program.

| structure | text |
|---|---|
| `LogTool` | D2, T4: records, the dyadic partition, quotas, logs, catalogs |
| `SmallTool` | B4 with E2 on its high cells |
| `Tools.cut` | B2 at one large crossing: high cells and one low cell |
| `HighTool A` | D4, one high cell with its groups `A` |
| `LowTool A'` | D5, one low cell with its groups `A'` |
| `NameTool` | R2, R5, B5, O4: the searches of one generation for the incoming family |
| `DoorTool` | E1 |

The desk is `One.Kit.desk`, the test `testProg`, the capture `captureT`.

**Conventions.**  All dates are dates of the file, except in `Gen.birth`, `LogKit.path … index` (the clock of the group).  Programs of birth, events and closing return a new state; the old one is not used again, but every state answers for all dates since its birth.  Fields without `Steps` are single reads; if such a field takes a date and has to search for it, the search is in the `Steps` of the record that it returns.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (Ev)
open WaveLIS (Point)

/-! ### What is given to a program -/

/-- **What does not change in a group**: the numbers of the step, the seed, `b = bits n`, and the place. -/
structure Fix where
  N : Num
  sd : Seed
  b : ℕ
  I : Place

/-- A new region of the vertical partition: its box, the number `p` of records in it, and its points by slots. -/
structure Plan where
  dom : Box
  p : ℕ
  pts : List Point

/-- One region or one term at its birth: `p` records in its **generation** (so `y = p / S²`), the date `D`, and the points of its own span (heights in `(r₁, c₂]`) at this date, by increasing slot; slots, heights and events are always in the orientation of the place. -/
structure Plot where
  fx : Fix
  dom : Box
  p : ℕ
  D : ℕ
  pts : List Point

/-! ### What every kind of term offers -/

/-- A high cell with the state `σ`: the fields of `TermKit` for it; a layer is given by its number.  `turned`: `none` after the birth; if the last event has changed the reference of the searches, the changes of both legs, one pair of lists for each layer (small cell: every event; large cell: at an adoption). -/
structure HighKit (σ : Type) where
  Grab : Type
  stand : σ → List StandLayer
  stay : σ → ℕ → Bool → Fixed
  mark : σ → ℕ → ℤ → Steps Point
  pts : σ → ℕ → Steps (List Point)
  grab : σ → ℕ → Steps Grab
  leg : Grab → ℕ → Entry × Entry
  turned : σ → Option (List (List Shift × List Shift))

/-- Another term with the state `σ`.  `pts` is asked only in small triangles. -/
structure FlatKit (σ : Type) where
  Grab : Type
  across : σ → ℕ → ℕ → Screen
  values : σ → ℕ → List (ℤ × ℤ) → Steps (List ℤ)
  grab : σ → ℕ → Steps Grab
  mat : Grab → Entry
  pts : σ → ℕ → Steps (List Point)
  last : σ → ℕ → Steps ℕ
  kept : σ → ℕ → Entry

namespace HighKit

variable {σ τ : Type}

/-- Two kinds of high cells together. -/
def sum (X : HighKit σ) (Y : HighKit τ) : HighKit (σ ⊕ τ) where
  Grab := X.Grab ⊕ Y.Grab
  stand := Sum.elim X.stand Y.stand
  stay := Sum.elim X.stay Y.stay
  mark := Sum.elim X.mark Y.mark
  pts := Sum.elim X.pts Y.pts
  grab := Sum.elim (fun s t => do let g ← X.grab s t; return .inl g) fun s t => do let g ← Y.grab s t; return .inr g
  leg := Sum.elim X.leg Y.leg
  turned := Sum.elim X.turned Y.turned

end HighKit

namespace FlatKit

variable {σ τ : Type}

def sum (X : FlatKit σ) (Y : FlatKit τ) : FlatKit (σ ⊕ τ) where
  Grab := X.Grab ⊕ Y.Grab
  across := Sum.elim X.across Y.across
  values := Sum.elim X.values Y.values
  grab := Sum.elim (fun s t => do let g ← X.grab s t; return .inl g) fun s t => do let g ← Y.grab s t; return .inr g
  mat := Sum.elim X.mat Y.mat
  last := Sum.elim X.last Y.last
  kept := Sum.elim X.kept Y.kept
  pts := Sum.elim X.pts Y.pts

end FlatKit

/-! ### The programs of a step -/

/-- **D2, T4.**  `birth`: the records of the points `Z`, and the first partition.  `event D v`: the state with the event in its log, the generations that see `v` **before** the event, and those of them whose quota is now reached, with the regions that replace them.  `put R`: the new generations with their terms, also those that replace others; the names are given outside.  `sees y`: the active generations that see the height `y`. -/
structure LogTool where
  St : Type
  birth : Fix → List Point → Steps (St × List Plan)
  event : Fix → ℕ → Ev → St → Steps (St × List Gen × List (Gen × List Plan))
  put : List Gen → St → Steps St
  sees : St → ℤ → Steps (List Gen)
  kit : St → LogKit

/-- **B4 with E2**, one small triangle.  Its terms are numbered `0, 1, …` in the order of the list of `build`; `event` and `close` return the terms that have changed, with their numbers.  `near C t γ x j`: E2 at the layer `γ`. -/
structure SmallTool where
  St : Type
  High : Type
  Flat : Type
  build : Plot → Steps (St × List (Box × (High ⊕ Flat)))
  event : Fix → ℕ → Ev → St → Steps (St × List (ℕ × (High ⊕ Flat)))
  close : Fix → ℕ → St → Steps (St × List (ℕ × (High ⊕ Flat)))
  high : HighKit High
  flat : FlatKit Flat
  near : Fix → High → ℕ → ℕ → ℤ → ℤ → Steps (Option ℤ)

/-- **D4, one high cell of a large crossing**, with the groups `A` of its layers in its state.  `birth`: layers of B3, starting trees of P5, groups, static profiles, the first index and the solvers of T3.  `event`: first the groups that see the event, then a due adoption, with `expose` at the groups. -/
structure HighTool (A : Maker) where
  St : Type
  birth : Plot → Steps St
  event : Fix → ℕ → Ev → St → Steps St
  close : Fix → ℕ → St → Steps St
  kit : HighKit St

/-- **D5, the low cell of a large crossing**, with the groups `A` of its two rows.  `event`: first the groups, then a due opening, with `open_` at the groups. -/
structure LowTool (A : Maker) where
  St : Type
  birth : Plot → Steps St
  event : Fix → ℕ → Ev → St → Steps St
  close : Fix → ℕ → St → Steps St
  kit : FlatKit St

/-- What a search program may read: the group, its logs, its terms after the last event, and the lent family. -/
structure Desk₀ where
  fx : Fix
  log : LogKit
  kit : TermKit
  q : Lent

/-- **The searches for the incoming family** (R2, R5, B5; O4 for an artificial family).
The programs get the logs and terms of the state after the whole command; `move` is not called for a generation that closes.
`St`: the searches of **one generation**, through all dates since they were set up: for real names; for artificial names only if it was born after the opening, until the next one.  `start real π D`: at the date `D`, for the family of the present period, which has begun at `π`: a new generation, or the first family.  `move D v`: after the event `v`, for a generation that sees it; `TermKit.turned`, `last` say whether a reference has changed.  `set D L`: the next family, by those changes `L` that are not uniform on the generation.
`view π t` (artificial `π`: the own `St` of a generation if it is born after `π`, else `opened π`): all searches for the frozen family of the period `π` on the terms at the date `t`; `find g`: the searches of the generation number `g`; `opened π`: what the parent gave at the opening `π`, if there was one. -/
structure NameTool where
  σ : Type
  [inhσ : Inhabited σ]
  τ : Type
  St : Type
  start : Desk₀ → (real : Bool) → (π : ℕ) → Gen → ℕ → Steps St
  move : Desk₀ → Gen → ℕ → Ev → St → Steps St
  set : Desk₀ → Gen → ℕ → List Shift → St → Steps St
  view : Desk₀ → (find : ℕ → Option St) → (opened : ℕ → Steps (Option (Took × Low.Versions Low.Ver))) → ℕ → ℕ → One.View σ τ

/-- **E1**, for the root.  `near`: E2 at a small high cell. -/
structure DoorTool where
  door : Fix → LogKit → TermKit → (few : Term → Bool) → (near : Term → ℕ → ℕ → ℤ → ℤ → Steps (Option ℤ)) → ℕ → Rates.Door

/-- **All programs that the step is composed of.**  `cut`: the terms of one large crossing, each with the points of its span; `true` for a high cell. -/
structure Tools where
  log : LogTool
  small : SmallTool
  cut : Plot → Steps (List (Box × Bool × List Point))
  high : ∀ A : Maker, HighTool A
  low : ∀ A : Maker, LowTool A
  name : NameTool
  door : DoorTool

attribute [instance] NameTool.inhσ

end RangeLIS.Curve.Ind
