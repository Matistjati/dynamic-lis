import RangeLIS.Curve.CStep

/-!
# The composition: the life of one object, and what has to be proved about its tool

**Paper:** `thm:levels`.

A cell, a triangle, or the logs of a group do not know the group they live in.  So the claims about a tool are proved for **one object alone through its life**: the birth, then the events in its span, one after the other, and perhaps the closing.  `CInv*.lean` shows that the state of a group after any commands consists of such lives; then the parts of the step for `compose T B` follow.

| object | life | contract |
|---|---|---|
| logs and partition | `LogTool.at` | `LogOk` (CLogs.lean) |
| the terms of a large crossing | — | `CutOk` |
| a high cell of a large crossing | `HighTool.at` | `HighOk` |
| a low cell | `LowTool.at` | `LowOk` |
| a small triangle | `SmallTool.at` | `SmallOk` |

**The claims are `HighTerm`, `FlatTerm` themselves**, for the `TermKit` with this one cell in it (`HighKit.one`, `FlatKit.one`) and the meaning `depthOf`.  `M` is any meaning; `Living` says all that may be used about it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)

/-! ### Lives -/

/-- The span of the box `b` as a place: the slab of `I`, the labels `r₁ … c₂`; `u`: the birth. -/
def _root_.RangeLIS.Curve.Ind.Place.sub (I : Place) (b : Box) (u : ℕ) : Place := ⟨I.g, I.a, I.b, b.r₁, b.c₂, u⟩

/-- One event after the other. -/
def runT {σ : Type} (f : ℕ → Ev → σ → Steps σ) : List (ℕ × Ev) → σ → Steps σ
  | [], x => do tick; return x
  | v :: L, x => do
    tick
    let y ← f v.1 v.2 x
    runT f L y

/-- **A life**: the birth at the date `u`, the events in the span of `b` until the date `v`, and the closing at `v` if `shut`. -/
def lifeT {σ : Type} (birth : Steps σ) (event : ℕ → Ev → σ → Steps σ) (close : ℕ → σ → Steps σ) (W : Truth) (I : Place) (b : Box) (u v : ℕ) (shut : Bool) : Steps σ := do
  let x ← birth
  let y ← runT event ((I.sub b u).dated W u v) x
  if shut then close v y else return y

/-- The same life, given by the list of its events and the closing date. -/
def lifeL {σ : Type} (birth : Steps σ) (event : ℕ → Ev → σ → Steps σ) (close : ℕ → σ → Steps σ) (evs : List (ℕ × Ev)) (shut : Option ℕ) : Steps σ := do
  let x ← birth
  let y ← runT event evs x
  match shut with
  | some v => close v y
  | none => return y

theorem lifeT_eq {σ : Type} (birth : Steps σ) (event : ℕ → Ev → σ → Steps σ) (close : ℕ → σ → Steps σ) (W : Truth) (I : Place) (b : Box) (u v : ℕ) (shut : Bool) :
    lifeT birth event close W I b u v shut = lifeL birth event close ((I.sub b u).dated W u v) (if shut then some v else none) := by
  cases shut <;> rfl

def _root_.RangeLIS.Curve.Ind.HighTool.at {A : Maker} (T : HighTool A) (W : Truth) (I : Place) (q : Plot) (v : ℕ) (shut : Bool) : Steps T.St := lifeT (T.birth q) (T.event q.fx) (T.close q.fx) W I q.dom q.D v shut
def _root_.RangeLIS.Curve.Ind.LowTool.at {A : Maker} (T : LowTool A) (W : Truth) (I : Place) (q : Plot) (v : ℕ) (shut : Bool) : Steps T.St := lifeT (T.birth q) (T.event q.fx) (T.close q.fx) W I q.dom q.D v shut

/-- Changed terms back to their places in the list of all terms. -/
def storeL {α : Type} : List (ℕ × α) → List α → Steps (List α)
  | [], l => do tick; return l
  | x :: L, l => do
    tick
    storeL L (l.set x.1 x.2)

/-- A small triangle with the list of its terms, in the order of `build`. -/
def _root_.RangeLIS.Curve.Ind.SmallTool.at (T : SmallTool) (W : Truth) (I : Place) (q : Plot) (v : ℕ) (shut : Bool) : Steps (T.St × List (T.High ⊕ T.Flat)) :=
  lifeT (do let r ← T.build q; return (r.1, r.2.map Prod.snd))
    (fun D e x => do let r ← T.event q.fx D e x.1; let l ← storeL r.2 x.2; return (r.1, l))
    (fun D x => do let r ← T.close q.fx D x.1; let l ← storeL r.2 x.2; return (r.1, l)) W I q.dom q.D v shut

/-! ### One cell as a kit, and its meaning -/

/-- The kit in which every term is the high cell `x`. -/
def _root_.RangeLIS.Curve.Ind.HighKit.one {σ : Type} (X : HighKit σ) (x : σ) (n b : ℕ) : TermKit where
  b := b
  ext := 4 * n + 4
  steep := 8 * n + 8
  Grab := X.Grab
  σ := Unit
  τ := Unit
  high _ := true
  tag C γ := Nat.pair C.name γ
  stand _ := X.stand x
  stay _ := X.stay x
  mark _ := X.mark x
  pts _ := X.pts x
  across _ _ _ := calmScreen
  values _ _ _ := return []
  grab _ := X.grab x
  leg := X.leg
  turned _ := X.turned x
  mat _ _ _ := return 0
  last _ t := return t
  kept _ _ _ _ := return 0
  view _ _ _ := ⟨0, 0, fun _ => return [], fun _ => return []⟩

/-- The kit in which every term is the other cell `x`. -/
def _root_.RangeLIS.Curve.Ind.FlatKit.one {σ : Type} (X : FlatKit σ) (x : σ) (n b : ℕ) : TermKit where
  b := b
  ext := 4 * n + 4
  steep := 8 * n + 8
  Grab := X.Grab
  σ := Unit
  τ := Unit
  high _ := false
  tag C γ := Nat.pair C.name γ
  stand _ := []
  stay _ _ _ := GroupSt.noFixed
  mark _ _ _ := return (0, 0)
  pts _ := X.pts x
  across _ := X.across x
  values _ := X.values x
  grab _ := X.grab x
  leg _ _ := (fun _ _ => return 0, fun _ _ => return 0)
  turned _ := none
  mat := X.mat
  last _ := X.last x
  kept _ := X.kept x
  view _ _ _ := ⟨0, 0, fun _ => return [], fun _ => return []⟩

/-- **The adoption dates of a layer.**  `E` is the length of the file, after all dates: so `find E` is the number of the last adoption so far; after it only numbers above `E`. -/
def adoptAt (l : StandLayer) (E i : ℕ) : ℕ := let m := (l.A.find E).val; if i ≤ m then (l.A.date i).val else E + (i - m)

/-- **The meaning of the high cells**: both extended legs of the true points at each date, read off the programs `pts` and `mark`. -/
noncomputable def depthOf (T : TermKit) (I : Place) (E : ℕ) : Depth where
  A C l t := legFirst (T.pts C t).val I.a (fun q => (T.mark C l.id q).val) T.ext
  C C l t := legSecond (T.pts C t).val I.b (fun q => (T.mark C l.id q).val) T.ext
  ht C l q := (T.mark C l.id q).val.2
  at_ _ l := adoptAt l E
  steep := T.steep

/-! ### What is known of an object -/

/-- **The generation `g` with the box `q.dom`** (its own, or the box of one of its cells) at the present date `D`: `v` is its last date, `v = D` as long as it is in use. -/
structure Living (W : Truth) (I : Place) (N : Num) (M : Meaning) (g : Gen) (q : Plot) (D v : ℕ) (shut : Bool) : Prop where
  place : I.Ok W
  fix : q.fx = ⟨N, W.seed, bits W.n, I⟩
  dates : (I.D₀ ≤ q.D ∧ q.D ≤ v) ∧ v ≤ D ∧ D ≤ W.es.length
  birth : I.date W g.birth = q.D
  until_ : I.until_ W M.G g D = v
  shut : if shut then g ∉ M.G.V (I.loc W D) else g ∈ M.G.V (I.loc W D) ∧ v = D
  box : q.dom.Proper ∧ I.d ≤ q.dom.r₁ ∧ q.dom.c₂ ≤ I.e
  inside : g.dom.r₁ ≤ q.dom.r₁ ∧ q.dom.c₂ ≤ g.dom.c₂
  /-- D2: `p` records, among them all points -/
  recs : q.p = held (M.recs g.birth) g.dom ∧ q.p ≤ I.cap W D
  list : (∀ c, c ∈ q.pts ↔ c ∈ (I.sub q.dom q.D).pop W q.D) ∧ q.pts.Pairwise (fun c c' => c.1 < c'.1) ∧ q.pts.length ≤ q.p
  /-- the quotas `⌊p / S⌋` and `Q_s` with `M Q_s ≤ S`, the last event included; `M p / S` is small against the chains of a high cell by `Num.Ok.bins` -/
  quota : if g.dom.Small then q.p ≤ N.S ^ 2 ∧ (I.sub q.dom q.D).loc W v * Sample.bins W.n ≤ N.S else N.S ^ 2 < q.p ∧ (I.sub q.dom q.D).loc W v * N.S ≤ q.p
  /-- records are never forgotten -/
  grown : q.p ≤ held (M.recs (I.loc W v)) g.dom

/-- The bound for all that a generation pays before its closing: `≲ S + p + S c` for `c` events. -/
def dueT (N : Num) (K : ℕ) (W : Truth) (I : Place) (q : Plot) (v : ℕ) : ℕ := K * (N.S + q.p) + K * N.S * (I.sub q.dom q.D).loc W v

end RangeLIS.Curve.Ind.Comp
