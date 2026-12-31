import RangeLIS.Curve.IStep
import RangeLIS.Curve.ERightStatements

/-!
# E1: the program of the door — one raw score at a kept date (definitions only)

**Paper:** `lem:query`, `lem:assignments`.

A query of the root is one pair `(x, j)`; `Rates.askT` (`EOuterDefs.lean`) asks the door in this order.

| text (E1) | here |
|---|---|
| "Locate the current term of `(l-1, r)` in the exterior height tree." | `findT`: `LogKit.near` lists the `≲ 1` terms with the exit `j`; `ownerT` finds the only one that owns `(x, j)`; `kindOf` |
| "Use a direct read on a small ordinary term." | `valueT`: `TermKit.values` on one pair |
| "At a small high term enumerate all eligible pivots and compare their two-leg scores"; E2, (37): a layer for `≲ 1 + √(m_C/S)` | `near`: the program of E2 at one layer, given by the step |
| "At a large low rectangle use (21) … at one point." | `TermKit.values` on a list of one pair |
| "At a large high layer list all eligible pivots in height order" | `marksT`: two bisections by the heights of the pivots (`TermKit.mark`), then the numbers between |
| "obtaining one ordered point list on each leg by pairing the pivots with the given fixed start or end.  In the first leg use the turned orientation." | `firstLegT`, `secondLegT`: the entries of both legs at the date (`Adopted.now`) |
| "Take the largest feasible sum over all layers … An empty layer contributes no candidate." | `Rates.askT`, `Rates.layerT`, `Rates.bestT`; a layer without an eligible pivot gives `none` |

`Doors`: **the step uses this program**; for the composed step this is true by definition (`doorTool`, `DoorPartK.lean`).
`NearGoal`: E2 at the small high cells, a hypothesis of the door; it is the clause `few` of `Rates.Door.Good`, that is `Few.Clause`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Mat)

/-! ### The term of a pair -/

/-- The first term of a list that owns the pair. -/
def ownerT (x j : ℤ) : List (Gen × Term) → Steps (Option (Gen × Term))
  | [] => do tick; return none
  | c :: L => do
    tick
    if c.2.dom.Owns x j then return some c else ownerT x j L

/-- What kind of term it is: high or not, in a small triangle or in a large crossing. -/
def kindOf (T : TermKit) (c : Gen × Term) : Rates.Kind :=
  if T.high c.2 then (if c.1.dom.Small then .few else .high) else if c.1.dom.Small then .direct else .low

/-- **"Locate the current term of `(x, j)`"** at the date `t`. -/
def findT (L : LogKit) (T : TermKit) (t : ℕ) (x j : ℤ) : Steps (Term × Rates.Kind) := do
  let c ← L.near t j
  let o ← ownerT x j c
  match o with
  | none => return (⟨0, ⟨0, 0, 0, 0⟩⟩, .direct)
  | some c => return (c.2, kindOf T c)

/-- **"a direct read"**. -/
def valueT (T : TermKit) (t : ℕ) (C : Term) (x j : ℤ) : Steps ℤ := do
  let v ← T.values C t [(x, j)]
  return v.headD 0

/-! ### The layers of a large high cell -/

/-- The numbers of the layers, from `γ` on. -/
def seatsT : ℕ → List StandLayer → Steps (List ℕ)
  | _, [] => do tick; return []
  | γ, _ :: E => do
    tick
    let r ← seatsT (γ + 1) E
    return γ :: r

/-- The pivot number `p₀ + i` is not below `x`. -/
def fromT (T : TermKit) (C : Term) (γ : ℕ) (p₀ x : ℤ) (i : ℕ) : Steps Bool := do
  let c ← T.mark C γ (p₀ + i)
  return decide (x ≤ c.2)

/-- The pivot number `p₀ + i` is above `j`. -/
def aboveT (T : TermKit) (C : Term) (γ : ℕ) (p₀ j : ℤ) (i : ℕ) : Steps Bool := do
  let c ← T.mark C γ (p₀ + i)
  return decide (j < c.2)

/-- One entry of a list that is made for this question: the pass goes to the end, so it pays for the whole list. -/
def wholeT {α : Type} : List α → ℕ → Steps (Option α)
  | [], _ => do tick; return none
  | x :: L, 0 => do
    tick
    let _ ← lenL L
    return some x
  | _ :: L, γ + 1 => do tick; wholeT L γ

/-- The layer number `γ` of the high cell `C`. -/
def standAtT (T : TermKit) (C : Term) (γ : ℕ) : Steps (Option StandLayer) := wholeT (T.stand C) γ

/-- **"list all eligible pivots in height order"**: those with a height from `x` to `j`. -/
def marksT (T : TermKit) (C : Term) (γ : ℕ) (x j : ℤ) : Steps (List ℤ) := do
  let o ← standAtT T C γ
  match o with
  | none => return []
  | some l => do
    let m := (l.p₁ + 1 - l.p₀).toNat
    let a ← bisT (fromT T C γ l.p₀ x) (m + 1) 0 m
    let b ← bisT (aboveT T C γ l.p₀ j) (m + 1) 0 m
    countT (b - a) (l.p₀ + a)

/-- The first leg of the layer `γ` at the date `t`, at ordered pairs (start, pivot). -/
def firstLegT (T : TermKit) (t : ℕ) (C : Term) (γ : ℕ) (L : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let o ← standAtT T C γ
  match o with
  | none => return []
  | some l => l.A.now t L

/-- The second leg, at ordered pairs (pivot, end). -/
def secondLegT (T : TermKit) (t : ℕ) (C : Term) (γ : ℕ) (L : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let o ← standAtT T C γ
  match o with
  | none => return []
  | some l => l.C.now t L

/-! ### The door -/

/-- **The door at the date `t`.**  `near C t γ x j`: E2 at the layer `γ` of the small high cell `C`. -/
def doorT (L : LogKit) (T : TermKit) (near : Term → ℕ → ℕ → ℤ → ℤ → Steps (Option ℤ)) (t : ℕ) : Rates.Door where
  find := findT L T t
  direct := valueT T t
  low C := T.values C t
  layers C := seatsT 0 (T.stand C)
  near C := near C t
  marks := marksT T
  first := firstLegT T t
  second := secondLegT T t

/-- **The step uses this program.**  `near`: its program for E2. -/
structure Doors (Φ : Step) where
  near : ∀ {N : Num} {A A' : Maker}, (Φ.make N A A').State → Term → ℕ → ℕ → ℤ → ℤ → Steps (Option ℤ)
  door : ∀ {N : Num} {A A' : Maker} (s : (Φ.make N A A').State) (t : ℕ), (Φ.make N A A').door s t = doorT (Φ.log s) (Φ.terms s) (near s) t

/-! ### What the door owes, and what it is owed -/

variable {Φ : Step} (E : Doors Φ) (Ψ : Sense Φ) (N : Num) (K : ℕ) {A A' : Maker} (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (Φ.make N A A'))

/-- **E2 at the small high cells**, at every kept date: for every pair of the cell the program `near` gives the largest sum of each layer, and some layer attains the raw score, for `≲ 1 + q` a layer.  `ps γ`, `A γ`, `B γ`: the eligible pivots and the legs, as the owner of the program has them. -/
def NearGoal : Prop := let M := Ψ.m N Z Z' W r
  ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → ∀ g ∈ M.G.V (r.I.loc W t), g.dom.Small → ∀ C ∈ g.terms, (r.kit W k).high C = true → ∀ x j, C.dom.Owns x j →
    let ls := List.range ((r.kit W k).stand C).length
    ∃ ps A B, Rates.Layered ls ps A B x j (r.I.score W t x j) ∧
      ∀ γ ∈ ls, Rates.Largest (fun p => p ∈ ps γ) (fun p => A γ x p + B γ p j) (E.near (r.play W.seed k) C t γ x j).val ∧ (E.near (r.play W.seed k) C t γ x j).cost ≤ K * (1 + N.q)

/-- **E1 with the prices that the terms offer.**  `DoorGoal` with the additive price `K P_C` in place of `P_C`: the readings of a term cost `≲ 1 + b + P_C` (`FlatTerm.values`, `Adopted.Good.now_`), and `≲` contains the power `K` also at `P_C`. -/
def DoorGoalK : Prop := let M := Ψ.m N Z Z' W r
  ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → ((Φ.make N A A').door (r.play W.seed k) t).Good M.G (r.I.loc W t) N.S (fun C => K * M.PC C) K N.V N.q

end RangeLIS.Curve.Ind
