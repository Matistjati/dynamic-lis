import RangeLIS.Curve.RJointDefs
import RangeLIS.PaperText.ASwitchDefs

/-!
# O3, step 1: the searches of one term (definitions only)

**Paper:** `lem:opening`.

Source: O3, "Here are the searches for a group of either row", items 1–3.  Statements: `OTermStatements.lean`.

`TermOps`: what the sweep needs of one ordinary term or of one high **layer** (every layer is a term of its own: "For a high term take the largest layer offer").  A version belongs to weights `w` on the sites `x₀ … x₁`.

* `start`: the version of the weights zero, "With zero site weights, inclusion gives a direct initial restricted optimizer … with both ties" (`zeroPick`).
* `bump s x`: one more on the sites `x … x₁`.  **Every** normalized change of O3 is of this form: "If it contains the first site, apply the opposite shift to the remaining suffix".
* `offer s j`: "compare offers of terms incident to its terminal": the best physical offer at the terminal `j`, `none` if the layer has no pivot for it: "skip terminals admitting no pivot when making physical offers".

`oneSolver`: "use R2 on its sites with the fixed raw scores", "with the first legs": the implicit switch tree of R2 (`Sw`) for one name, whose weights are a store of private shifts.
`Plain`: an ordinary term.  Its columns are the terminals.
`Layered`: a nonempty layer: "and a second switch tree on **all** its pivots with the resulting first-product weights and the second legs"; "Initialize the second tree explicitly over the pivots, `≲ 1 + r`" (`secondT`, the switch tree of paper 2, `lem:switch`).
`Layered.bumpT`: "For each effective unit shift in a high term repair its first tree. The first maximum changes on one signed interval of pivots. Locate it by the higher-state extreme test … Use the second tree for exactly that interval change."

**Differences against the text.**  (1) The interval of pivots is a suffix, since every shift is a suffix; one search finds its first pivot, on the new tree.  (2) The weights of the second tree are read from the first one, not stored.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Vec)
open DynLIS.CubeBlock (K3.first K3.last)
open RangeLIS.PaperText (Switch.SwT)

namespace Low

/-- **One term, as the sweep sees it**: sites `x₀ … x₁`, terminals `z₀ … z₁`. -/
structure TermOps (σ : Type) where
  x₀ : ℤ
  x₁ : ℤ
  z₀ : ℤ
  z₁ : ℤ
  start : Steps σ
  bump : σ → ℤ → Steps σ
  offer : σ → ℤ → Steps (Option ℤ)

/-! ### The implicit tree of R2 for one name -/

/-- **The direct restricted optimizer for zero weights**: a matrix that does not increase in the site has its maximum at the first site; the last winner is found by bisection. -/
def zeroPick (a : Entry) : Pick := fun _ p s t => do
  let u ← a s p
  let r ← K3.last s t fun x => do
    let v ← a x p
    return decide (v = u)
  return (s, r)

/-- One name, with the sites `x₀ … x₁` and the columns `c₀ … c₁`. -/
def oneSlab (x₀ x₁ c₀ c₁ : ℤ) (d : ℕ) : Slab := ⟨0, 0, x₀, x₁, c₀, c₁, d⟩

/-- The weights of a version. -/
def weightT (s : Vec × Sw) : Entry := fun _ x => s.1.get zeroCold x

/-- **A restricted question**: the maximum over the sites `s … t` at the column `p`, its least and its greatest winner. -/
def oneAskT (a : Entry) (X : Slab) (W : Vec × Sw) (p s t : ℤ) : Steps (ℤ × ℤ × ℤ) := jointAskT (zeroPick a) X (weightT W) a W.2 0 p s t

/-- One name with private unit shifts, on the whole order of sites. -/
def oneSolver (a : Entry) (X : Slab) : Solver (Vec × Sw) where
  ask W p := oneAskT a X W p X.x₀ X.x₁
  shift W up v v' := do
    let w ← W.1.add zeroCold v v' (if up then 1 else -1)
    let J ← jointSetT (zeroPick a) X (weightT (w, W.2)) a W.2 [(0, v, v', if up then 1 else -1)] []
    return (w, J)

/-! ### Ordinary terms and layers -/

/-- A version: the first tree with its shifts; for a layer also the second tree. -/
structure Ver where
  one : Vec × Sw
  two : Option Switch.SwT

/-- **An ordinary term.**  `a` reads its matrix on all sites and terminals, with a steep extension where `j < x`; `2 ^ d` is more than the number of sites. -/
structure Plain where
  x₀ : ℤ
  x₁ : ℤ
  z₀ : ℤ
  z₁ : ℤ
  d : ℕ
  a : Entry

def Plain.slab (T : Plain) : Slab := oneSlab T.x₀ T.x₁ T.z₀ T.z₁ T.d

def Plain.ops (T : Plain) : TermOps Ver where
  x₀ := T.x₀
  x₁ := T.x₁
  z₀ := T.z₀
  z₁ := T.z₁
  start := do
    let s ← lineStart T.x₀ T.x₁
    return ⟨s, none⟩
  bump s x := do
    let s' ← (oneSolver T.a T.slab).shift s.one true x T.x₁
    return ⟨s', none⟩
  offer s j := do
    let r ← (oneSolver T.a T.slab).ask s.one j
    return some r.1

/-- **A nonempty layer**: pivots `p₀ … p₁` in the order of their heights `h`; `a`, `c` read the two legs with the steep extensions of H. -/
structure Layered where
  x₀ : ℤ
  x₁ : ℤ
  z₀ : ℤ
  z₁ : ℤ
  p₀ : ℤ
  p₁ : ℤ
  d : ℕ
  a : Entry
  c : Entry
  h : ℤ → Steps ℤ

namespace Layered

variable (T : Layered)

def slab : Slab := oneSlab T.x₀ T.x₁ T.p₀ T.p₁ T.d

/-- The numbers of pivots and of terminals. -/
def marks : ℕ := (T.p₁ + 1 - T.p₀).toNat
def ends : ℕ := (T.z₁ + 1 - T.z₀).toNat

/-- An entry of the second product at the version `s` of the first tree, `W(p) + C(p, j)` with `W(p) = max_x (w(x) + A(x, p))`; `v` are private shifts of the pivots.  Pivots and terminals are counted from zero. -/
def entryT (s : Vec × Sw) (v : ℤ → Steps ℤ) (i j : ℕ) : Steps ℤ := do
  let u ← (oneSolver T.a T.slab).ask s (T.p₀ + i)
  let e ← v (T.p₀ + i)
  let w ← T.c (T.p₀ + i) (T.z₀ + j)
  return u.1 + e + w

/-- No private shifts. -/
def plain : ℤ → Steps ℤ := fun _ => return 0

/-- "Initialize the second tree explicitly over the pivots." -/
def secondT (s : Vec × Sw) : Steps Switch.SwT := RangeLIS.PaperText.Switch.build (fun _ => 0) T.ends (T.entryT s plain) 0 (T.marks - 1)

/-- One more on the sites `x … x₁`: the first tree, the pivots `v … p₁` whose first maximum rises, and the second tree at the seam before `v`. -/
def bumpT (s : Ver) (x : ℤ) : Steps Ver := do
  let s₁ ← (oneSolver T.a T.slab).shift s.one true x T.x₁
  let v ← K3.first T.p₀ T.p₁ fun p => do
    let r ← (oneSolver T.a T.slab).ask s₁ p
    return decide (x ≤ r.2.1)
  match s.two with
  | none => return ⟨s₁, none⟩
  | some t =>
    if v = T.p₀ ∨ v = T.p₁ + 1 then return ⟨s₁, some t⟩
    else
      let t' ← RangeLIS.PaperText.Switch.repair (fun _ => 0) T.ends (T.entryT s₁ plain) t 0 (T.marks - 1) [(v - 1 - T.p₀).toNat]
      return ⟨s₁, some t'⟩

/-- The best offer of an eligible pivot: "skip terminals admitting no pivot". -/
def offerT (s : Ver) (j : ℤ) : Steps (Option ℤ) := do
  let h₀ ← T.h T.p₀
  match s.two with
  | none => return none
  | some t =>
    if j < h₀ then return none
    else
      let r ← RangeLIS.PaperText.Switch.ask (T.entryT s.one plain) true t 0 (T.marks - 1) (j - T.z₀).toNat
      return some r.1

def ops : TermOps Ver where
  x₀ := T.x₀
  x₁ := T.x₁
  z₀ := T.z₀
  z₁ := T.z₁
  start := do
    let s ← lineStart T.x₀ T.x₁
    let t ← T.secondT s
    return ⟨s, some t⟩
  bump := T.bumpT
  offer := T.offerT

/-! ### The second product as the old optimizer of H -/

/-- A version of the second product with private unit shifts of the pivots. -/
structure Two where
  ver : Ver
  v : Vec

/-- The two places where the shift of `v … v'` cuts the pivots, from zero. -/
def seams (v v' : ℤ) : List ℕ := (if T.p₀ < v ∧ v ≤ T.p₁ then [(v - 1 - T.p₀).toNat] else []) ++ if T.p₀ ≤ v' ∧ v' < T.p₁ then [(v' - T.p₀).toNat] else []

/-- "It gives the unrestricted shifts of H in particular": the old optimizer `max_p (W(p) + C(p, j))`, with both extreme winners. -/
def twoSolver : Solver Two where
  ask s j := do
    let t := s.ver.two.getD .leaf
    let r ← RangeLIS.PaperText.Switch.ask (T.entryT s.ver.one (s.v.get zeroCold)) true t 0 (T.marks - 1) (j - T.z₀).toNat
    let r' ← RangeLIS.PaperText.Switch.ask (T.entryT s.ver.one (s.v.get zeroCold)) false t 0 (T.marks - 1) (j - T.z₀).toNat
    return (r.1, T.p₀ + r.2, T.p₀ + r'.2)
  shift s up v v' := do
    let w ← s.v.add zeroCold v v' (if up then 1 else -1)
    let t ← RangeLIS.PaperText.Switch.repair (fun _ => 0) T.ends (T.entryT s.ver.one (w.get zeroCold)) (s.ver.two.getD .leaf) 0 (T.marks - 1) (T.seams v v')
    return ⟨⟨s.ver.one, some t⟩, w⟩

/-- The version of a settled name without private shifts. -/
def twoStart (s : Ver) : Steps Two := do
  let v ← Vec.start T.p₀ T.p₁
  return ⟨s, v⟩

end Layered

end Low

end RangeLIS.Curve
