import RangeLIS.Short.ClaimsTop

/-!
# Short proof, contract 11: clocks, and the lives of the parts

**Paper:** `sec:sizes`, `sec:periods`, `sec:epochs`.

| words of the text | here |
|---|---|
| "A unit counts the events that concern its slab and its heights since its birth. This is its *age*." | `Life.age` |
| "the lifetime `u x`"; "It is used only until its age is `u x`" | `lifetime` (contract 3), `Life.Quota` |
| the time between two saves is a *period*: it begins at `Life.saved` and ends with the next `renew` | `Life.saved`, `Life.date` (contract 2) |
| an *epoch*: the events `k E + 1 … (k+1) E`, `E = S R` | `rootLife`, `Outer.run` (contracts 1, 6) |
| *Event*, line 2: "if the unit is not suspended and its age is `u x` now" | `Life.Worn` |
| *Save*, line 1: "for each unit that is not suspended and has an age of at least `u x / 2`" | `Life.Old` |
| "with the date `τ₀` of the last save"; "Then it gives it all events since `τ₀` that concern the unit" | the child life of the structure for a fixed date begins right after the last `renew`: `k₀` in `Life.child` |
| a part gets the events that concern it, and is treated at a save only "with an event in the period" | `thin`: `finish` and `renew` are passed on only if there was an event since the last `renew`; `Life.child` |
| the parts of a unit are right if the unit is | `child_right` (`PlanLives.lean`) |

`toward W I J v`: the event `v` of the place `I` as an event of the part `J`: turned, if `J` is in the turned grid (first legs, divider); `none` if it does not concern `J`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place)

/-- An event of a place with the orientation `g`, seen in the part `J`. -/
def toward (X n : ℕ) (g : Bool) (J : Place) (v : Ev) : Option Ev :=
  let v' := if J.g = g then v else v.turn X n
  if v'.InBox J.a J.b J.d J.e then some v' else none

/-- **The commands for a part.**  `b`: an event has concerned it since its last save. -/
def thin (F : Ev → Option Ev) : Bool → List (ℕ × Cmd) → List (ℕ × Cmd)
  | _, [] => []
  | b, (D, .event v) :: l => match F v with
    | some v' => (D, .event v') :: thin F true l
    | none => thin F b l
  | b, (D, .finish) :: l => if b then (D, .finish) :: thin F b l else thin F b l
  | b, (D, .renew) :: l => if b then (D, .renew) :: thin F false l else thin F b l

namespace Life
variable (r : Life) (W : Truth)

/-- **The life of a part** that is born after the command `k₀` of its parent (`0`: with the parent), until the command `k₁`. -/
def child (G : Given) (k₀ k₁ : ℕ) : Life := ⟨G, thin (toward W.X W.n r.G.I.g G.I) false ((r.cs.take k₁).drop k₀), r.date k₁⟩

/-- **The age** after `k` commands. -/
def age (k : ℕ) : ℕ := (r.G.I.own W r.G.I.D₀ (r.date k)).length
/-- *Event*, line 2. -/
def Worn (k : ℕ) : Prop := r.age W k = lifetime W.n r.G.N.S r.G.x
/-- *Save*, line 1. -/
def Old (k : ℕ) : Prop := lifetime W.n r.G.N.S r.G.x ≤ 2 * r.age W k
end Life

/-- What is given to the part agrees with the history and with the parent: everything in `Life.Right` that is not about commands. -/
structure Given.Fits (G : Given) (W : Truth) (D : ℕ) (P : Given) : Prop where
  nums : G.N = P.N
  seed : G.sd = W.seed
  born : G.I.D₀ = D
  place : G.I.Ok W
  list : G.Z = ptsOf W G.I D
  srcs : (∀ v ∈ G.src, (G.I.a ≤ v.1 ∧ v.1 ≤ G.I.b) ∧ G.I.d ≤ v.2 ∧ v.2 ≤ G.I.e) ∧ G.src.Pairwise fun v v' => v.2 < v'.2 ∧ v'.1 ≤ v.1
  few : 2 * G.N.g * G.src.length ≤ G.N.S
  /-- what concerns the part concerns the parent -/
  sub : ∀ v : Ev, (toward W.X W.n P.I.g G.I v).isSome → v.InBox P.I.a P.I.b P.I.d P.I.e

/-! ### Parts without events -/

/-- A part that no event has concerned since its last save, as a finished one: nothing has changed. -/
def Side.still (s : Side) : Side := ⟨s.old, s.old, Curve.calmScreen, fun _ => return some 0⟩
def TermView.still (τ : TermView) : TermView := { τ with body := match τ.body with
  | .ord s => .ord s.still
  | .high ls => .high (ls.map fun l => ⟨l.ps, l.fst.still, l.snd.still⟩) }
def GView.still (V : GView) : GView := { V with term := fun j => do return (← V.term j).map TermView.still
                                                legs := V.legs.still }

end RangeLIS.Short
