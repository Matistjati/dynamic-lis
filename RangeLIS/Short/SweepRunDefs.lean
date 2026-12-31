import RangeLIS.Short.SweepTerm

/-!
# Short proof: the sweep (program)

**Paper:** Procedure *Sweep* (`sec:sweep`).

| line of the procedure | here |
|---|---|
| 1 "for each term of each group: live maxima for the weights `0`" | `preT` (items, one-column structures), then `installT` inside `groupsT` |
| 2 "find all drops of `dv` by binary searches" | `dropsOfT` |
| 3 to 7, group by group: *First*, all drops, "find the last site at which `F^f` falls" | `groupsT` of the library, with the items of `preT` |
| *Raise* "for each term that has the sites `x''-1` and `x''`"; "**in a high term, for each layer**: the first live maximum returns the interval of pivots where `w` grows" | `Layered.bumpT`: the interval may be empty (no pivot grows) or contain all pivots; then the second tree stays as it is |
| "Results" | `crossT`: one rectangle for all, one for each place where the profile of `x₁` grows, one for each drop |

**Nothing found.**  A search that finds nothing returns the number behind the last candidate; `offer` returns `none` if a layer has no pivot or no pivot below the end, and `outputT` takes the maximum of the others; a layer without pivots is `blankOps`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block Stair climbT entryT groupsT famT crossT famReadT)
open RangeLIS.Curve.Ind (Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (lg)
open Pass (Term)

/-- Line 1, one group. -/
structure Pre where
  block : Low.Block Ver
  items : Items
  terms : Dic (TermView × List Cols)

def preOneT (n : ℕ) (V : GView) : Steps Pre := do
  let B ← blockT n (2 * L n) (lg n) V
  let l ← V.all
  let D ← termsT n (2 * L n) V l .nil
  return ⟨B.1, B.2, D⟩

/-- Line 1, `k` groups from the group `f` on. -/
def preT (n : ℕ) (G : ℕ → GView) : ℕ → ℕ → Steps (List Pre)
  | 0, _ => do tick; return []
  | k + 1, f => do
    tick
    let p ← preOneT n (G f)
    let r ← preT n G k (f + 1)
    return p :: r

/-- What the sweep keeps of a group. -/
structure GroupKept where
  items : Items
  terms : Dic (TermView × List Cols)
  kept : Low.Kept Ver

def keepT : List Pre → List (Low.Kept Ver) → Steps (List GroupKept)
  | p :: ps, K :: Ks => do
    tick
    let r ← keepT ps Ks
    return ⟨p.items, p.terms, K⟩ :: r
  | _, _ => do tick; return []

/-- Line 2: all inputs, from the places where `dv` falls.  From the divider to lower starts `dv` grows, from zero. -/
def dropsOfT (d μ : ℤ) (dv : ℤ → Steps ℤ) : Steps Stair := do
  let R ← climbT (μ - d) (fun y => dv (μ - y)) (μ - d).toNat 0 0
  entryT μ ⟨0, R, []⟩

/-- **The desk of a low calculation.**  `cold`: the terms that were prepared after the sweep. -/
structure LowSt where
  groups : Array GroupKept
  last : Sweep
  rects : List Rect
  cold : Dic TermDesk

/-- **Sweep**, for the names `I.d … μ`. -/
def lowSweepT (n t : ℕ) (I : Place) (μ : ℤ) (dv : ℤ → Steps ℤ) (G : ℕ → GView) : Steps LowSt := do
  let P ← preT n G t 1
  let S ← dropsOfT I.d μ dv
  let B ← mapL Pre.block P
  let R ← groupsT I.d μ I.d I.e B S
  let A ← famT I.d μ I.d I.e R.2
  let X ← crossT I.d μ I.e R.2
  let K ← keepT P R.1
  return ⟨K.toArray, A, X, .nil⟩

/-- The desk of a term in a group, found by its corner. -/
def groupDesk (n : ℕ) (g : GroupKept) (t : Term) : Steps (Option TermDesk) := do
  let k ← Dic.getT (2 * L n) (corner n t) g.items.at_
  let r ← Dic.getT (2 * L n) (corner n t) g.terms
  match k, r with
  | some k, some r => return some (sweepDesk (lg n) g.kept k.1 r.1 r.2)
  | _, _ => return none

/-! ### Line 1 for all groups -/

variable {n : ℕ} {G : ℕ → GView}

theorem pre_spec : ∀ (k f : ℕ), (preT n G k f).val.length = k ∧ (∀ i < k, (preT n G k f).val[i]? = some (preOneT n (G (f + i))).val) ∧ (preT n G k f).cost = ∑ i ∈ Finset.range k, ((preOneT n (G (f + i))).cost + 1) + 1
  | 0, f => by simp [preT]
  | k + 1, f => by
    obtain ⟨h1, h2, h3⟩ := pre_spec k (f + 1)
    refine ⟨by simp [preT, h1], fun i hi => ?_, ?_⟩
    · cases i with
      | zero => simp [preT]
      | succ i =>
        have := h2 i (by omega)
        simp only [preT, val_bind, val_pure, List.getElem?_cons_succ, this]
        rw [show f + 1 + i = f + (i + 1) by ring]
    · rw [Finset.sum_range_succ']
      simp only [preT, cost_bind, cost_pure, cost_tick, h3, add_zero]
      have : ∑ i ∈ Finset.range k, ((preOneT n (G (f + 1 + i))).cost + 1) = ∑ i ∈ Finset.range k, ((preOneT n (G (f + (i + 1)))).cost + 1) := Finset.sum_congr rfl fun i _ => by rw [show f + 1 + i = f + (i + 1) by ring]
      rw [this]; omega

theorem keep_spec : ∀ (ps : List Pre) (Ks : List (Low.Kept Ver)), (∀ (i : ℕ) (p : Pre) (K : Low.Kept Ver), ps[i]? = some p → Ks[i]? = some K → (keepT ps Ks).val[i]? = some ⟨p.items, p.terms, K⟩) ∧ (keepT ps Ks).cost ≤ ps.length + 1
  | [], Ks => by simp [keepT]
  | p :: ps, [] => by simp [keepT]
  | p :: ps, K :: Ks => by
    obtain ⟨h1, h2⟩ := keep_spec ps Ks
    refine ⟨fun i p' K' e1 e2 => ?_, ?_⟩
    · cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e1 e2; subst e1; subst e2; rfl
      | succ i => exact h1 i p' K' (by simpa using e1) (by simpa using e2)
    · simp only [keepT, cost_bind, cost_pure, cost_tick, List.length_cons]; omega

end RangeLIS.Short
