import RangeLIS.Short.UnitDefs

/-!
# Short proof, the program of a group, part 2: the height tree, names, and the view

**Paper:** `sec:sizes`, `sec:periods` (procedures *Event* and *Save*).

| words of the text | here |
|---|---|
| "for each unit that the event concerns": one path | `UTree.eventT` |
| "for each unit with an event in the period": a unit without an event has none below it, so the walk stops there | `UTree.finishT`, `UTree.renewT` |
| line 5, 8: replaced units, a node divided further | `buildT`, `UTree.renewT` |
| the terms of the group | `nameOf`: the name in the unit, the height that finds the unit in the tree (`d` of a leaf, `μ` of a crossing), and two bits: crossing or leaf, suspended or not |

**Names**: a name that appears was not there before the command (this is what the contract asks): a suspended unit has another second bit; a unit is replaced only by the command after its suspension or later, so the new unit has another second bit than the old one, too.  A name can come back after some commands; then it is reported as new.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)

/-- The number of a term in the group. -/
def nameOf (n : ℕ) (c s : Bool) (h j : ℕ) : ℕ := ((j * (n + 1) + h) * 4) + (2 * c.toNat + s.toNat)

variable {A : Makers}

namespace UPart
/-- The height that finds the unit. -/
def key (U : UPart A) : ℕ := (if U.kind = .cross then U.G.mid else U.G.I.d).toNat
def name (U : UPart A) (j : ℕ) : ℕ := nameOf U.G.sd.n (decide (U.kind = .cross)) U.sus U.key j

/-- The names of some of its terms, in front of `acc`. -/
def namesT (U : UPart A) : List ℕ → List ℕ → Steps (List ℕ)
  | [], acc => do tick; return acc
  | j :: l, acc => do
    tick
    namesT U l (U.name j :: acc)
end UPart

/-- **A height tree.** -/
inductive UTree (A : Makers)
  | leaf (U : UPart A)
  | cross (U : UPart A) (lo hi : UTree A)

/-- A new unit, with the names of all its terms. -/
def newT (κ : Kind) (G : Given) (acc : List ℕ) : Steps (UPart A × List ℕ) := do
  let U ← UPart.birthT A κ G
  let js ← U.view.all
  let acc ← U.namesT js acc
  return (U, acc)

/-- *Build* on the heights `[d, e]`. -/
def buildT (G : Given) (D : ℕ) : ℕ → ℤ → ℤ → List PaperText.Below.Pt → List ℕ → Steps (UTree A × List ℕ)
  | 0, d, e, Z, acc => do
    tick
    let r ← newT .leaf (treePart G D .leaf d e 1 0 Z).G acc
    return (.leaf r.1, r.2)
  | f + 1, d, e, Z, acc => do
    let m ← lenL Z
    if m ≤ G.N.S ^ 2 ∨ e ≤ d + 1 then
      let r ← newT .leaf (treePart G D .leaf d e 1 0 Z).G acc
      return (.leaf r.1, r.2)
    else
      let μ := (d + e + 1) / 2
      let r ← newT .cross (treePart G D .cross d e (sizeOf G.N.S m) μ Z).G acc
      let Z₁ ← filterL (fun c => decide (d < c.2 ∧ c.2 ≤ μ - 1)) Z
      let Z₂ ← filterL (fun c => decide (μ < c.2 ∧ c.2 ≤ e)) Z
      let lo ← buildT G D f d (μ - 1) Z₁ r.2
      let hi ← buildT G D f μ e Z₂ lo.2
      return (.cross r.1 lo.1 hi.1, hi.2)

namespace UTree

/-- *Event*: one path. -/
def eventT (R : Rule) (τ₀ D : ℕ) (v : Ev) : UTree A → List ℕ → Steps (UTree A × List ℕ)
  | .leaf U, acc => do
    tick
    if U.Hears v then
      let r ← U.eventT R τ₀ D v
      let acc ← r.1.namesT r.2 acc
      return (.leaf r.1, acc)
    else return (.leaf U, acc)
  | .cross U lo hi, acc => do
    tick
    if U.Hears v then
      let r ← U.eventT R τ₀ D v
      let acc ← r.1.namesT r.2 acc
      let l ← eventT R τ₀ D v lo acc
      let h ← eventT R τ₀ D v hi l.2
      return (.cross r.1 l.1 h.1, h.2)
    else return (.cross U lo hi, acc)

/-- *Save*, lines 1 to 4. -/
def finishT (R : Rule) (τ₀ D : ℕ) : UTree A → List ℕ → Steps (UTree A × List ℕ)
  | .leaf U, acc => do
    tick
    if U.k = 0 then return (.leaf U, acc)
    else
      let r ← U.finishT R τ₀ D
      let acc ← r.1.namesT r.2 acc
      return (.leaf r.1, acc)
  | .cross U lo hi, acc => do
    tick
    if U.k = 0 then return (.cross U lo hi, acc)
    else
      let r ← U.finishT R τ₀ D
      let acc ← r.1.namesT r.2 acc
      let l ← finishT R τ₀ D lo acc
      let h ← finishT R τ₀ D hi l.2
      return (.cross r.1 l.1 h.1, h.2)

/-- *Save*, lines 5 to 8. -/
def renewT (D : ℕ) (G : Given) : UTree A → List ℕ → Steps (UTree A × List ℕ)
  | .leaf U, acc => do
    tick
    if U.k = 0 then return (.leaf U, acc)
    else if U.sus then
      let Z ← U.pointsT
      buildT G D (U.G.I.e - U.G.I.d).toNat U.G.I.d U.G.I.e Z acc
    else
      let r ← U.renewT D
      let acc ← r.1.namesT r.2 acc
      return (.leaf r.1, acc)
  | .cross U lo hi, acc => do
    tick
    if U.k = 0 then return (.cross U lo hi, acc)
    else if U.sus then
      let Z ← U.pointsT
      let m ← lenL Z
      let r ← newT .cross (treePart G D .cross U.G.I.d U.G.I.e (sizeOf G.N.S m) U.G.mid Z).G acc
      let l ← renewT D G lo r.2
      let h ← renewT D G hi l.2
      return (.cross r.1 l.1 h.1, h.2)
    else
      let r ← U.renewT D
      let acc ← r.1.namesT r.2 acc
      let l ← renewT D G lo acc
      let h ← renewT D G hi l.2
      return (.cross r.1 l.1 h.1, h.2)

/-! ### Reading -/

/-- The unit with the kind `c` and the height `h`. -/
def findT (c : Bool) (h : ℕ) : UTree A → Steps (Option (UPart A))
  | .leaf U => do
    tick
    return if c = false ∧ U.key = h then some U else none
  | .cross U lo hi => do
    tick
    if c = true ∧ U.key = h then return some U
    else if (h : ℤ) < U.G.mid then findT c h lo else findT c h hi

/-- The units; only for statements and tests. -/
def gatherU : UTree A → List (UPart A)
  | .leaf U => [U]
  | .cross U lo hi => U :: (gatherU lo ++ gatherU hi)

/-- The names that `f` gives, in all units with `p`; a unit without `p` has none with `p` below it. -/
def gatherT (p : UPart A → Bool) (f : GView → Steps (List ℕ)) : UTree A → List ℕ → Steps (List ℕ)
  | .leaf U, acc => do
    tick
    if p U then
      let js ← f U.view
      U.namesT js acc
    else return acc
  | .cross U lo hi, acc => do
    tick
    if p U then
      let js ← f U.view
      let acc ← U.namesT js acc
      let acc ← gatherT p f lo acc
      gatherT p f hi acc
    else return acc

/-- The term with a name of the group. -/
def termT (n : ℕ) (t : UTree A) (j : ℕ) : Steps (Option TermView) := do
  let i := j / 4
  match ← t.findT (decide (j / 2 % 2 = 1)) (i % (n + 1)) with
  | some U => if U.sus = decide (j % 2 = 1) then U.view.term (i / (n + 1)) else return none
  | none => return none

end UTree

/-! ### The group -/

/-- **A group**: what was given at its birth, the height tree, the starting unit, the date of the last save. -/
structure UState (A : Makers) where
  G : Given
  tree : UTree A
  start : Option (UPart A)
  save : ℕ

namespace UState

/-- The starting unit at a date, for the points `Z`. -/
def startT (G : Given) (D : ℕ) (Z : List PaperText.Below.Pt) : Steps (UPart A) := do
  let m ← lenL Z
  if m ≤ 2 * G.N.S then UPart.birthT A .bottom { G with I := { G.I with D₀ := D }, Z := Z, x := 1 }
  else UPart.birthT A .leg { G with I := { G.I with D₀ := D }, Z := Z, x := sizeOf G.N.S m }

/-- A command for the starting unit. -/
def startActT (R : Rule) (G : Given) (τ₀ D : ℕ) (U : UPart A) : Cmd → Steps (UPart A)
  | .event v => do
    let r ← U.eventT R τ₀ D v
    return r.1
  | .finish => do
    tick
    if U.k = 0 then return U
    else
      let r ← U.finishT R τ₀ D
      return r.1
  | .renew => do
    tick
    if U.k = 0 then return U
    else if U.sus then
      let Z ← U.pointsT
      startT G D Z
    else
      let r ← U.renewT D
      return r.1

def birthT (A : Makers) (G : Given) : Steps (UState A × List ℕ) := do
  let t ← buildT G G.I.D₀ (G.I.e - G.I.d).toNat G.I.d G.I.e G.Z []
  if G.src.isEmpty then return (⟨G, t.1, none, G.I.D₀⟩, t.2)
  else
    let U ← startT G G.I.D₀ G.Z
    return (⟨G, t.1, some U, G.I.D₀⟩, t.2)

def actT (R : Rule) (s : UState A) (D : ℕ) (c : Cmd) : Steps (UState A × List ℕ) := do
  let t ← match c with
    | .event v => s.tree.eventT R s.save D v []
    | .finish => s.tree.finishT R s.save D []
    | .renew => s.tree.renewT D s.G []
  let τ := match c with | .renew => D | _ => s.save
  match s.start with
  | none => return (⟨s.G, t.1, none, τ⟩, t.2)
  | some U =>
    let U ← startActT R s.G s.save D U c
    return (⟨s.G, t.1, some U, τ⟩, t.2)

/-- **What the group offers.** -/
def view (s : UState A) : GView where
  all := s.tree.gatherT (fun _ => true) GView.all []
  term := s.tree.termT s.G.sd.n
  ends z := s.tree.gatherT (fun U => decide (U.G.I.d ≤ z ∧ z ≤ U.G.I.e)) (fun V => V.ends z) []
  sites x := s.tree.gatherT (fun U => decide (U.G.I.d ≤ x ∧ x ≤ U.G.I.e)) (fun V => V.sites x) []
  marked := s.tree.gatherT (fun U => decide (0 < U.k)) GView.marked []
  legs := match s.start with
    | some U => U.view.legs
    | none => idleSide

end UState

/-- The rule of the text for the numbers of a birth. -/
def ruleOf (G : Given) : Rule := paper (quota G.sd.n G.N.S)

/-- A group with any rule of suspension (for the tests). -/
def groupWith (R : Given → Rule) (A : Makers) : GMaker where
  State := UState A
  birth G := do
    let r ← UState.birthT A G
    return r.1
  act s D c := s.actT (R s.G) D c
  view := UState.view

/-- **The program of a group** from the programs of its units. -/
def groupOf (leaf cross : GMaker) (leg bottom fixLeg fixTrans : SMaker) : GMaker := groupWith ruleOf ⟨leaf, cross, leg, bottom, fixLeg, fixTrans⟩

end RangeLIS.Short.Clock
