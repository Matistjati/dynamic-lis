import RangeLIS.Curve.QHFlank
import RangeLIS.Curve.THLayer
import RangeLIS.Curve.CContracts

/-!
# D4, one high cell: what is true of its state at a date (definitions only)

**Paper:** `lem:high-step`.

The statements are in `PCellStatements.lean`; the end is `HighOk B highTool` (`CContracts.lean`).

| text | here |
|---|---|
| D2, B2: the cell `q` in the true history until the date `v`, with `p = S² y` records | `Site` |
| "Every `H = H(y)` events of the cell" | `tms`: the dates of the adoptions, **a function of the history only** (number `i` is the date when the span has seen `i H` events) |
| B3, the draws, "keep duplicates"; an empty one is replaced | `picks`, a function of the birth only |
| the points of the span at a date, by increasing slot | `row` |
| "They have one fixed initial oracle, the static reads at birth", "the previous direct cut profiles" | `Flank.Own` |
| "The per-pivot changes. Use R1 on each leg" | `Layer.Moved` |
| all together | `Layer.Good`, `Cell.Good` |
| what the groups have cost: births, first families, events | `Script.spent`, `Flank.Bill`, `Cell.Bill` |

**Shares.**  `Flank.Good` is what the screens need: the tree, the logs, the profiles at every cut, the groups.  `LayGood`, `Layer.TreesGood`, `StayGood` are the solvers of T2 and T3.  The rest is here.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)

/-- **What a group has cost without its adoptions**: its birth, its first family, all events.  The later families are paid by the adoption that makes them (`AdoptOk`), where their lists are known. -/
def Script.spent {A : Maker} (r : Script A) (sd : Seed) : ℕ := r.work sd r.cs.length + ∑ m ∈ (Finset.range r.cs.length).filter (fun m => r.starts m = [] ∧ ∃ c ∈ r.cs[m]?, c.2.change = true), r.price sd m

namespace Tall

open WaveLIS (Point)
open RangeLIS.PaperText.Below (turnPt turnV)
open RangeLIS.BelowHalf (layersS)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log Lay)
open Comp

variable {A : Maker}

/-! ### The cell in the history -/

/-- **A high cell of a large crossing** with its box and its points at the birth in `q`, until the date `v`, the last event included. -/
structure Site (W : Truth) (I : Place) (N : Num) (q : Plot) (v : ℕ) : Prop where
  place : I.Ok W
  fix : q.fx = ⟨N, W.seed, bits W.n, I⟩
  dates : I.D₀ ≤ q.D ∧ q.D ≤ v ∧ v ≤ W.es.length
  box : (q.dom.r₁ ≤ q.dom.r₂ ∧ q.dom.r₂ < q.dom.c₁ ∧ q.dom.c₁ ≤ q.dom.c₂) ∧ I.d ≤ q.dom.r₁ ∧ q.dom.c₂ ≤ I.e
  /-- the records are heights of the whole group -/
  large : N.S ^ 2 < q.p ∧ ∃ D ≥ v, q.p ≤ I.cap W D
  list : (∀ c, c ∈ q.pts ↔ c ∈ (I.sub q.dom q.D).pop W q.D) ∧ q.pts.Pairwise (fun c c' => c.1 < c'.1) ∧ q.pts.length ≤ q.p
  /-- D2: at most `⌊S y⌋ = ⌊p / S⌋` events, the last one included.  B3 needs `M` times as few events as records of the chains: that is `M ≤ V` with `tall` -/
  quota : (I.sub q.dom q.D).loc W v * N.S ≤ q.p
  /-- B2: the longest chain of the span is `≥ V y / S · …`, that is `Λ S ≥ V p`; and (22) for each pair of the cell -/
  tall : N.V * q.p ≤ N.S * (I.score W q.D q.dom.r₁ q.dom.c₂).toNat ∧
    Sample.bins W.n * (I.score W q.D q.dom.r₁ q.dom.c₂).toNat ≤ Sample.bins W.n * (I.score W q.D q.dom.r₂ q.dom.c₁).toNat + 2 * (I.score W q.D q.dom.r₁ q.dom.c₂).toNat

section
variable (W : Truth) (I : Place) (q : Plot)

/-- The span as a place, born with the cell. -/
abbrev home : Place := I.sub q.dom q.D

/-- `H`. -/
abbrev _root_.RangeLIS.Curve.Ind.Plot.per : ℕ := period q.fx q.p

/-- **The dates of the adoptions**: number `0` is the birth, number `i` the date of the event `i H` of the span; after the end of the history only numbers. -/
noncomputable def tms (i : ℕ) : ℕ := by
  classical exact if i * period q.fx q.p ≤ (home I q).loc W W.es.length then (home I q).date W (i * period q.fx q.p) else W.es.length + 1 + i

/-- **The pivots of all layers.** -/
def picks : List (List Point) := (Little.fullT (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2).val

/-- The points of the span at the date `t`, by increasing slot. -/
noncomputable def row (t : ℕ) : List Point := ((home I q).pop W t).toList.insertionSort fun c c' => c.1 ≤ c'.1

end

/-! ### One flank -/

/-- **The profiles of one leg**, behind `Flank.Good.score`: the ways of the names, the static scores at the birth, and in each version for each cut of a way the change since the birth. -/
structure Flank.Own (F : Flank A) (W : Truth) (N : Num) (p : ℕ) (tms : ℕ → ℕ) (κ : ℕ) : Prop where
  /-- D3, (26), (28): at most `1 + 8 A` ranges, so `8 A` groups in the first row; the number of all roles; "at most `⌊S² max(1, y/A)/4⌋` initial points apiece" (`EDivide.lean`) -/
  wide : F.net.width ≤ 8 * N.G ∧ (F.net.roles.length : ℤ) ≤ 2 * (F.n₁ - F.n₀ + 1) + F.net.width + 1
  start : ∀ r ∈ F.net.roles, 4 * N.G * ((F.spot r).pop W F.J.D₀).card ≤ max (N.G * N.S ^ 2) p
  ways : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → (F.way i).roles = F.net.route i ∧ (F.way i).cuts.toList = (F.at_ i).1 :: (F.net.route i).map Role.y
  base : ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ∀ c ∈ (F.way i).cuts.toList, ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → (F.bornT c i x).val = F.kept W F.J.D₀ c i x ∧ (F.bornT c i x).cost ≤ κ
  prof : ∃ ver, F.log.Is W.n tms ver ∧ ∀ m ≤ F.log.size, ∃ G, Table.Is F.n₀ F.n₁ (ver m).prof G ∧ ∀ i, F.n₀ ≤ i → i ≤ F.n₁ → ∃ P : Array Stripe, G i = some P ∧ P.size = (F.way i).cuts.size ∧
    ∀ (k : ℕ) (X : Stripe) (c : ℤ), P[k]? = some X → (F.way i).cuts[k]? = some c → ∃ w, X.IsFor F.J.d F.J.e w ∧ ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → w x = F.kept W (tms m) c i x - F.kept W F.J.D₀ c i x

/-- **The groups of one flank with what they have cost**, without the adoptions: `X` is the sum over the roles with a name. -/
def Flank.Bill (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ : ℕ) (F : Flank A) (tms : ℕ → ℕ) (D X : ℕ) : Prop := ∃ s : Role → Script A,
  (∃ G, Table.Is F.kids.lo F.kids.hi F.kids G ∧ ∀ r ∈ F.net.roles, r.p ≤ r.q → ∃ K, G r.id = some K ∧ K.Is Z W p k κ₀ F tms D r (s r)) ∧
    X = ((F.net.roles.filter fun r => decide (r.p ≤ r.q)).map fun r => (s r).spent W.seed).sum

/-! ### One layer -/

/-- The legs of a layer at the date `t`, on starts × pivots and pivots × terminals. -/
noncomputable def Layer.true_ (L : Layer A) (W : Truth) (I : Place) (q : Plot) (two : Bool) (t : ℕ) : Mat :=
  if two then legC L.lay (row W I q t) I.b (slope q.fx) else legA L.lay (row W I q t) I.a (slope q.fx)

def Layer.shape (L : Layer A) (z : Box) (two : Bool) : Shape := if two then full 0 L.lay.last z.c₁ z.c₂ else full z.r₁ z.r₂ 0 L.lay.last

def Layer.side (L : Layer A) (two : Bool) : Flank A := if two then L.two else L.one

/-- **The two flanks of a layer**: `two` in the orientation of the cell, `one` in the turned grid. -/
structure Layer.Linked (L : Layer A) (q : Plot) : Prop where
  two : L.two.J = placeTwo q.fx q.dom q.D ∧ (L.two.n₀ = 0 ∧ L.two.n₁ = L.lay.last) ∧ (L.two.c₀ = q.dom.c₁ ∧ L.two.c₁ = q.dom.c₂) ∧ ∀ p, 0 ≤ p → p ≤ L.lay.last → L.two.at_ p = L.lay.pt p
  one : L.one.J = placeOne q.fx q.dom q.D ∧ (L.one.n₀ = -L.lay.last ∧ L.one.n₁ = 0) ∧ (L.one.c₀ = q.fx.sd.n - q.dom.r₂ ∧ L.one.c₁ = q.fx.sd.n - q.dom.r₁) ∧
    ∀ p, 0 ≤ p → p ≤ L.lay.last → L.one.at_ (-p) = turnV q.fx.sd.X q.fx.sd.n (L.lay.pt p)

/-- **The changes of one leg at each adoption**: `V` in the coordinates of the cell, at most `h` intervals, and its R1 index. -/
def Layer.Moved (L : Layer A) (W : Truth) (I : Place) (q : Plot) (T : ℕ → ℕ) (h κ : ℕ) (two : Bool) : Prop := ∃ ver, (L.side two).log.Is W.n T ver ∧ (ver 0).V = [] ∧ ∀ i < (L.side two).log.size, let x := ver (i + 1)
  (∀ v ∈ x.V, (0 ≤ v.1 ∧ v.1 ≤ L.lay.last) ∧ v.2.1 ≤ v.2.2.1) ∧ x.V.length ≤ h ∧
    (∀ a b, (L.shape q.dom two).Feas a b → L.true_ W I q two (T (i + 1)) a b = L.true_ W I q two (T i) a b + if two then nameLine x.V a b else nameLine x.V b a) ∧
    ∃ X, x.index = some X ∧ Exact X.testT (L.shape q.dom two) (fun a b => L.true_ W I q two (T (i + 1)) a b - L.true_ W I q two (T i) a b) κ

/-- **One layer at the date `D`**, with the adoption dates `T`: for the cell `T = tms W I q`; between an event and the adoption that it completes the next date is still a number above `D`.  `B`: as in `Big`; `κ`: a power of the logarithm. -/
structure Layer.Good (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ B κ : ℕ) (I : Place) (q : Plot) (L : Layer A) (T : ℕ → ℕ) (D : ℕ) : Prop where
  /-- a drawn layer; so (23) holds for it (`PicksOk`) -/
  pick : L.lay.ps.toList ∈ picks q
  lay : LayGood L.lay I.a I.b q.dom W.n
  stay : StayGood L.lay.fix L.lay I.a I.b q.dom (slope q.fx) q.pts κ W.n
  linked : L.Linked q
  legs : ∀ two, (L.side two).Good Z W p k κ₀ B q.fx.N.F T D ∧ (L.side two).Own W q.fx.N q.p T κ
  size : L.one.log.size = L.two.log.size
  moved : ∀ two, L.Moved W I q T (4 * (L.lay.ps.size * (q.per + 1))) κ two
  trees : L.TreesGood q.fx q.dom T

/-- What all groups of a layer have cost. -/
def Layer.Bill (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ : ℕ) (L : Layer A) (T : ℕ → ℕ) (D X : ℕ) : Prop := ∃ x y, L.one.Bill Z W p k κ₀ T D x ∧ L.two.Bill Z W p k κ₀ T D y ∧ X = x + y

/-! ### The cell -/

/-- **The state of the cell at the date `D`.** -/
structure Cell.Good (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ B κ : ℕ) (I : Place) (q : Plot) (c : Cell A) (D : ℕ) : Prop where
  same : c.fx = q.fx ∧ c.dom = q.dom ∧ c.H = q.per
  /-- "Every `H` events" -/
  clock : ∀ L ∈ c.lays, (home I q).loc W D = L.two.log.size * q.per + c.age ∧ c.age < q.per
  lays : c.lays.map (fun L => L.lay.ps.toList) = picks q
  each : ∀ L ∈ c.lays, L.Good Z W p k κ₀ B κ I q (tms W I q) D
  points : ∀ t, q.D ≤ t → t ≤ D → (ptsT c t).val = row W I q t ∧ (ptsT c t).cost ≤ κ * ((row W I q t).length + 1)
  /-- "one balanced table of the points": version `i` has the date of the event `i` of the span and the points at that date -/
  shelf : ∃ day ver, c.pts.Is W.n day ver ∧ c.pts.size = (home I q).loc W D ∧ ∀ i ≤ c.pts.size, day i = (home I q).date W i ∧
    (ver i).Is (12 * W.n) I.a I.b (row W I q (day i)) (q.pts.length + i)
  /-- the changes are reported from an adoption until the next event -/
  turned : c.turned = if c.age = 0 ∧ 1 ≤ (home I q).loc W D then some (c.lays.map fun L => L.turnedT.val) else none

/-- What all groups of the cell have cost. -/
def Cell.Bill (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ : ℕ) (I : Place) (q : Plot) (c : Cell A) (D X : ℕ) : Prop :=
  ∃ x : List ℕ, List.Forall₂ (fun L x => L.Bill Z W p k κ₀ (tms W I q) D x) c.lays x ∧ X = x.sum

/-- The solvers of T3 at the closing date `v`. -/
def Cell.Shut (W : Truth) (I : Place) (q : Plot) (κ : ℕ) (c : Cell A) (v : ℕ) : Prop := List.Forall₂ (fun L F => StayGood F L.lay I.a I.b q.dom (slope q.fx) (row W I q v) κ W.n) c.lays c.fin

/-! ### The hypotheses of a step -/

/-- **A high cell in a step of the induction**: the numbers, the induction hypothesis for the place `k` of its groups, and the site. -/
structure Env (B b : ℕ) (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Place) (q : Plot) (v : ℕ) : Prop where
  big : Big B b p st κ₀ K₁ K'
  le : K ≤ K₁
  kids : Holds B p (p.num k.2) k κ₀ K A Z
  truth : W.Ok B ∧ W.n = p.n
  site : Site W I st.N q v
  high : st.high = some k
  /-- D3: a role with at most `S²` records, or with `2 A X' ≤ p`, is within `k` -/
  rank : ∀ X', (X' ≤ p.S ^ 2 ∨ 2 * st.N.G * X' ≤ q.p) → p.Within X' k

end Tall

end RangeLIS.Curve.Ind
