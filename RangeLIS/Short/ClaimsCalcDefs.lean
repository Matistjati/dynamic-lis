import RangeLIS.Short.ClaimsUnits
import RangeLIS.Short.AlongText

/-!
# Short proof, contract 7: calculations and their desks

**Paper:** `sec:calculation` (def:calculation, the desk (D1) to (D3), helpers).

| words of the text | here |
|---|---|
| "a slab, a range of heights, cuts that divide the slab into groups `1 … t`, and names in an order" | `CalcData` (the numbers a program has), `Calc` (with the place and the profiles) |
| "(i) For each `f` the names with `f_i ≤ f` are a suffix of the order" | `fst f`: the first name that has a profile at the cut `f`; the names are `fst f … i₁` |
| (eq:pass); "(ii) … ordered family at every date, and an event changes it by at most three signed patches"; "(iii) Profiles grow by at most `Ω` … do not fall, and the least best `x` is at most `z`" | `Calc.Ok`: `pass`, `rise`, `event`, `grow`, `site` |
| "There are two kinds", and the third one of lem:fixed, whose names are **not an antichain** | `legCalc`, `lowCalc`, `transCalc`, `calc_kinds` in `ClaimsCalc.lean` |
| "The desk … `°`" | `Desk τ`: a record of programs; `Desk.Good`: at the date `u` of the last save |
| "There are helpers for `T_f` on each ordinary term, for the two legs of each layer, and for the starting legs in each group" | the first two are in the `GView` of each group; `Parts.enter f`: names whose first cut is `f`, for `f = 0` the inputs of a low calculation |

A calculation has the range `I.d … I.e` of its place.  Nothing here says that names are points: this is what lem:fixed needs.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.Curve (Screen Entry Path full)
open RangeLIS.Curve.Ind (Truth Place)

/-- What a program knows of a calculation: groups `1 … t`, cuts `0 … t`, the first name at each cut, the last name. -/
structure CalcData where
  t : ℕ
  cuts : Array ℤ
  firsts : Array ℤ
  i₁ : ℤ

namespace CalcData
variable (C : CalcData)
def cut (f : ℕ) : ℤ := C.cuts.getD f 0
def fst (f : ℕ) : ℤ := C.firsts.getD f 0
/-- The place of the group `f`: the slab `(cut (f-1), cut f]` and all heights of the range. -/
def slab (I : Place) (f : ℕ) : Place := ⟨I.g, C.cut (f - 1), C.cut f, I.d, I.e, I.D₀⟩
/-- Names and heights at the cut `f`. -/
def shape (I : Place) (f : ℕ) : Shape := full (C.fst f) C.i₁ I.d I.e
/-- The names whose first cut is `f`, with the heights. -/
def newShape (I : Place) : ℕ → Shape
  | 0 => C.shape I 0
  | f + 1 => full (C.fst (f + 1)) (C.fst f - 1) I.d I.e
/-- Names, sites and ends of the passage through the group `f`. -/
def axis (I : Place) (f : ℕ) : Axis := ⟨C.fst (f - 1), C.i₁, I.d, I.e, I.d, I.e⟩
end CalcData

/-- **A calculation** in the place `I`; `F D f i z`: the profile `F^f_i(z)` at the date `D`. -/
structure Calc extends CalcData where
  I : Place
  F : ℕ → ℕ → Mat

/-- **def:calculation**, for all dates until `now`. -/
structure Calc.Ok (C : Calc) (W : Truth) (now : ℕ) : Prop where
  place : C.I.Ok W ∧ C.I.D₀ ≤ now ∧ now ≤ W.es.length
  cuts : (1 ≤ C.t ∧ C.cuts.size = C.t + 1 ∧ C.firsts.size = C.t + 1) ∧ (C.cut 0 = C.I.a ∧ C.cut C.t = C.I.b) ∧ ∀ f < C.t, C.cut f ≤ C.cut (f + 1)
  /-- (i) -/
  suffix : (∀ f < C.t, C.fst (f + 1) ≤ C.fst f) ∧ C.fst 0 ≤ C.i₁ + 1 ∧ C.fst C.t ≤ C.i₁
  /-- (eq:pass) -/
  pass : ∀ D, C.I.D₀ ≤ D → D ≤ now → ∀ f, 1 ≤ f → f ≤ C.t → C.fst (f - 1) ≤ C.i₁ → Product (C.axis C.I f) (C.F D (f - 1)) (transAt W (C.slab C.I f) D) (C.F D f)
  /-- (ii) -/
  rise : ∀ D, C.I.D₀ ≤ D → D ≤ now → ∀ f ≤ C.t, Rising (C.shape C.I f) (C.F D f)
  event : ∀ D, C.I.D₀ ≤ D → D < now → ∀ f ≤ C.t, Path (C.shape C.I f) (3 * (C.I.own W D (D + 1)).length) (C.F D f) (C.F (D + 1) f)
  /-- (iii) -/
  grow : ∀ D, C.I.D₀ ≤ D → D ≤ now → ∀ f ≤ C.t, ∀ i z, C.fst f ≤ i → i ≤ C.i₁ → C.I.d ≤ z → z < C.I.e → C.F D f i z ≤ C.F D f i (z + 1) ∧ C.F D f i (z + 1) ≤ C.F D f i z + Om W.n
  site : ∀ D, C.I.D₀ ≤ D → D ≤ now → ∀ f, 1 ≤ f → f ≤ C.t → ∀ i z x, C.fst (f - 1) ≤ i → i ≤ C.i₁ → C.I.d ≤ z → z ≤ C.I.e →
    First (C.axis C.I f) (C.F D (f - 1)) (transAt W (C.slab C.I f) D) (C.F D f) i z x → x ≤ z

/-! ### Helpers of the parts -/

/-- What the parts of a calculation supply at one moment: the group `f` (terms, legs), and the profiles at the first cuts.  In a leg calculation `enter (f+1)` is the field `legs` of the group; in the others only `enter 0` is not empty. -/
structure Parts where
  group : ℕ → GView
  enter : ℕ → Side

/-- The events of the part `f`: those of its slab; for `f = 0` those of the whole calculation. -/
def Calc.evts (C : Calc) (W : Truth) (u D : ℕ) : ℕ → ℕ
  | 0 => (C.I.own W u D).length
  | f + 1 => ((C.slab C.I (f + 1)).own W u D).length

/-- **Right parts** between the dates `u` and `D`: `ω`, `κ`, `cφ`, `cρ` as in `GView.Good`.  The group `f` has the sources `src f`, with the names from `fst f` on; the terms divide all pairs `x ≤ z` of the range. -/
structure Parts.Good (X : Parts) (C : Calc) (W : Truth) (u D ω κ cφ cρ : ℕ) (fin : Prop) (src : ℕ → List PaperText.Below.Pt) : Prop where
  group : ∀ f, 1 ≤ f → f ≤ C.t → (X.group f).Good W (C.slab C.I f) u D ω κ cφ cρ fin (Pairs C.I) (src f) (C.fst f)
  enter : ∀ f ≤ C.t, let e := C.evts W u D f; (X.enter f).Good (C.newShape C.I f) (C.F u f) (C.F D f) (3 * e) ω κ (cφ * e) (cρ * e) fin

/-! ### The desk -/

/-- **The desk**, for groups `f`, terms `j`, layers `q` and the two ends of `Z` (`false`: `c₀`, `true`: `c₁`). -/
structure Desk (τ : Type) where
  /-- (D1) all old profiles -/
  prof : ℕ → Entry
  /-- (D2) ordinary terms: live maxima for `F^{f-1}_i + T_f` -/
  live : (f j : ℕ) → OldRow.Old τ
  /-- (D2) layers: for `w_i` with the pivots as columns, and for `g_i` with the pivots as rows -/
  site : (f j q : ℕ) → OldRow.Old τ
  pivot : (f j q : ℕ) → OldRow.Old τ
  /-- (D3) for a site `x`: the largest `fl(x,p) + sl(p,c)` over an interval of pivots, and the least best pivot -/
  edge : (f j q : ℕ) → (last : Bool) → (x u v : ℤ) → Steps (ℤ × ℤ)

section
variable {τ : Type} (K : Desk τ) (C : Calc) (W : Truth) (u ω : ℕ)

/-- The desk of one ordinary term. -/
def Desk.OrdOk (f j : ℕ) (t : Pass.Term) : Prop := ∃ I, (K.live f j).Good t.X₀ t.X₁ t.C₀ t.C₁ (C.fst (f - 1)) C.i₁ (C.F u (f - 1)) (transAt W (C.slab C.I f) u) I ω

/-- The desk of one layer with at least one pivot. -/
def Desk.LayerOk (f j q : ℕ) (t : Pass.Term) (l : LayerView) : Prop := 1 ≤ l.ps.size →
  let y := l.at_ W (C.slab C.I f) u
  (∃ I, (K.site f j q).Good t.X₀ t.X₁ 1 l.W (C.fst (f - 1)) C.i₁ (C.F u (f - 1)) y.fl I ω) ∧
  (∃ I, (K.pivot f j q).Good 1 l.W t.C₀ t.C₁ (C.fst (f - 1)) C.i₁ (y.w t.X₀ t.X₁ (C.F u (f - 1))) y.sl I ω) ∧
  ∀ x, t.Site x → Picks (K.edge f j q false x) (fun p => y.fl x p + y.sl p t.C₀) ω 1 l.W ∧ Picks (K.edge f j q true x) (fun p => y.fl x p + y.sl p t.C₁) ω 1 l.W

/-- The desk of one term. -/
def Desk.TermOk (f j : ℕ) (τ : TermView) : Prop := match τ.body with
  | .ord _ => K.OrdOk C W u ω f j τ.box
  | .high ls => ∀ q l, ls[q]? = some l → K.LayerOk C W u ω f j q τ.box l

/-- **The desk of the last save** (date `u`), for the terms of the views `G`.  Direct reads of `T_f` and of the legs are in the views. -/
structure Desk.Good (G : ℕ → GView) : Prop where
  prof : ∀ f ≤ C.t, (K.prof f).Reads (C.shape C.I f) (C.F u f) ω
  terms : ∀ f, 1 ≤ f → f ≤ C.t → C.fst (f - 1) ≤ C.i₁ → ∀ j τ, ((G f).term j).val = some τ → K.TermOk C W u ω f j τ
end

/-! ### The kinds of calculations -/

/-- **A leg calculation**: `v i` are the sources; the profile at the cut `f` is the extended score from `v i` to `(cut f, z)`. -/
noncomputable def legCalc (W : Truth) (I : Place) (C : CalcData) (v : ℤ → PaperText.Below.Pt) : Calc := ⟨C, I, fun D f => Curve.legSecond (ptsOf W I D) (C.cut f) v (Om W.n)⟩

/-- "a source on a cut belongs to the group west of it, and one on the western border to group 1".  `range`: the first names are names, or one behind the last -/
def CalcData.Sorts (C : CalcData) (v : ℤ → PaperText.Below.Pt) (i₀ : ℤ) : Prop := C.fst 0 = C.i₁ + 1 ∧ C.fst C.t = i₀ ∧ (∀ f ≤ C.t, i₀ ≤ C.fst f ∧ C.fst f ≤ C.i₁ + 1) ∧ ∀ f, 1 ≤ f → f ≤ C.t → ∀ i, i₀ ≤ i → i ≤ C.i₁ → (C.fst f ≤ i ↔ (v i).1 ≤ C.cut f)

/-- `d_τ(x) = T_τ(min(x, μ), μ)` (eq:artificial). -/
noncomputable def dividerAt (W : Truth) (I : Place) (μ : ℤ) (D : ℕ) (x : ℤ) : ℤ := transAt W I D (min x μ) μ
/-- `ω^τ_i(x) = min(0, d(i) - d(x))`. -/
noncomputable def inputAt (W : Truth) (I : Place) (μ : ℤ) (D : ℕ) : Mat := fun i x => min 0 (dividerAt W I μ D i - dividerAt W I μ D x)

/-- **A low calculation**: names `d … μ`, all with the first cut `0`. -/
noncomputable def lowCalc (W : Truth) (I : Place) (C : CalcData) (μ : ℤ) : Calc := ⟨C, I, fun D f => match f with
  | 0 => inputAt W I μ D
  | f + 1 => joined ⟨I.d, μ, I.d, I.e, I.d, I.e⟩ (inputAt W I μ D) (transAt W ⟨I.g, I.a, C.cut (f + 1), I.d, I.e, I.D₀⟩ D)⟩

/-- **The calculation of lem:fixed for a transfer**: names are all heights `x`, "the profile of `x` at a cut is the extended transfer `T(x,·)` of the part of the slab west of this cut". -/
noncomputable def transCalc (W : Truth) (I : Place) (C : CalcData) : Calc := ⟨C, I, fun D f => transAt W ⟨I.g, I.a, C.cut f, I.d, I.e, I.D₀⟩ D⟩

/-- All names have the first cut `0`. -/
def CalcData.AllFirst (C : CalcData) (i₀ i₁ : ℤ) : Prop := C.i₁ = i₁ ∧ ∀ f ≤ C.t, C.fst f = i₀

/-- The cuts are right for the place. -/
def CalcData.CutsOk (C : CalcData) (I : Place) : Prop := (1 ≤ C.t ∧ C.cuts.size = C.t + 1 ∧ C.firsts.size = C.t + 1) ∧ (C.cut 0 = I.a ∧ C.cut C.t = I.b) ∧ ∀ f < C.t, C.cut f ≤ C.cut (f + 1)

/-- The sources as in `Life.Right.srcs`, at least one. -/
def Sources (I : Place) (src : List PaperText.Below.Pt) : Prop := src ≠ [] ∧ (∀ v ∈ src, (I.a ≤ v.1 ∧ v.1 ≤ I.b) ∧ I.d ≤ v.2 ∧ v.2 ≤ I.e) ∧ src.Pairwise fun v v' => v.2 < v'.2 ∧ v'.1 ≤ v.1

end RangeLIS.Short
