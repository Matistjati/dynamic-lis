import RangeLIS.Short.FixedNow
import RangeLIS.Short.FixedGap
import RangeLIS.Short.ClaimsLeg

/-!
# lem:fixed, part 3: the programs

**Paper:** `lem:fixed` (Fixed date).

| words of the text | here |
|---|---|
| "either the transfer of the slab on this range, or the extended legs"; "The old scores are read by lem:static-index" | `leg : Bool`; `sceneT`: the scores at all cuts, and their signed rectangles |
| "the signed rectangles of the present scores … prepare the difference to those of `τ₀`" | `Base.freshT`: `nowT`, `sceneT`, `gapT` |
| "As long as `k ≤ S`, we compute after each event …. For `k > S` we do this only when the helper is asked" | `few` |
| "We cut the slab after every `⌈m/g⌉` points …. In each group there is only one term, an ordinary leaf with the whole range. Its helper is the structure of this lemma for the transfer of the group"; "the helper for their starting legs is the structure of this lemma for the group and these sources" | `many`: `cutT`, `Chair`, `oneTerm` |
| "The live maxima are started … by lem:cold-desk (a)" | `coldsOf`; here at the birth, for `≲ 1 + m'` |
| "We use induction on `m`"; "at most `h + 1` steps until `m ≤ S`" | `fixS V h`: for at most `g^h` points |

`Dated`: everything that few and many points have in common: the scores at the birth, the log, and the finished helper.
**Difference.** For a transfer there is no empty group in the west: the names may have the first cut `0`, where the profile is that of an empty slab (`voidSide`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Entry Rect RectIndex Screen Sw sortT calmScreen triangleT)
open RangeLIS.Curve.Ind (Place)
open RangeLIS.BelowHalf.Store (Vec)
open DynLIS.CubeOuter (lg)
open OldRow (Old)

/-! ### Scores -/

/-- The extended scores at all slots `c` of the slab, by (name, height), and the signed rectangles of those at the eastern border. -/
def sceneT (leg : Bool) (G : Given) (Z : List PaperText.Below.Pt) : Steps ((ℤ → Entry) × List Rect) :=
  if leg then do
    let r ← LegRects.legRectsT Z G.src G.I.a G.I.b G.I.d G.I.e G.i₀
    let A ← toArrayL G.src
    return (fun c i z => do
      tick
      let v := A.getD (i - G.i₀).toNat (0, 0)
      if v.2 ≤ z then LegRects.legRead r.1 A.size G.I.a c G.I.d G.i₀ i z else return -Om G.sd.n * (v.2 - z), r.2)
  else do
    let r ← triangleT Z G.I.b G.I.d G.I.e
    return (fun c x z => do
      tick
      if x ≤ z then r.1.readT x c z else return -Om G.sd.n * (x - z), r.2)

/-- What is known from the birth on: the names `r₀ … r₁`, the scores and their rectangles. -/
structure Base where
  G : Given
  r₀ : ℤ
  r₁ : ℤ
  read : ℤ → Entry
  rects : List Rect

def baseT (leg : Bool) (G : Given) : Steps Base := do
  let s ← sceneT leg G G.Z
  if leg then
    let p ← lenL G.src
    return ⟨G, G.i₀, G.i₀ + p - 1, s.1, s.2⟩
  else return ⟨G, G.I.d, G.I.e, s.1, s.2⟩

/-- **The present scores**, and the index of the difference to those of the birth; `log`: the events, the newest one first. -/
def Base.freshT (leg : Bool) (B : Base) (log : List Ev) : Steps (Entry × RectIndex) := do
  let Z ← nowT B.G.Z log
  let s ← sceneT leg B.G Z
  let A ← gapT B.r₀ B.r₁ B.G.I.d B.G.I.e s.2 B.rects
  return (s.1 B.G.I.b, A)

/-! ### The common part -/

/-- What the helper of a period needs in addition. -/
structure Body where
  St : Type
  birth : Base → Steps St
  /-- after an event; the log contains it, and `k` is its length -/
  event : Base → St → ℕ → Ev → (log : List Ev) → (k : ℕ) → Steps St
  screen : Base → St → (log : List Ev) → (k : ℕ) → Screen

structure DSt (X : Body) where
  B : Base
  log : List Ev
  k : ℕ
  fin : Option (Entry × RectIndex)
  st : X.St

def DSt.act {X : Body} (leg : Bool) (s : DSt X) (D : ℕ) : Cmd → Steps (DSt X)
  | .event v => do
    tick
    let t ← X.event s.B s.st D v (v :: s.log) (s.k + 1)
    return ⟨s.B, v :: s.log, s.k + 1, none, t⟩
  | .finish => do
    let f ← s.B.freshT leg s.log
    return { s with fin := some f }
  | .renew => return s

def DSt.side {X : Body} (s : DSt X) : Side :=
  let old := s.B.read s.B.G.I.b
  match s.fin with
  | some f => ⟨old, f.1, gapScreen f.2, f.2.testT⟩
  | none => ⟨old, old, if s.k = 0 then calmScreen else X.screen s.B s.st s.log s.k, fun _ => return some 0⟩

/-- **The structure for a fixed date** with a given body. -/
def dated (leg : Bool) (X : Body) : SMaker where
  State := DSt X
  birth G := do
    let B ← baseT leg G
    let s ← X.birth B
    return ⟨B, [], 0, none, s⟩
  act s D c := s.act leg D c
  side s := s.side

/-! ### Few points -/

/-- The helper that computes everything when it is asked. -/
def lateScreen (A : Steps RectIndex) : Screen := ⟨fun l => do let A ← A; (gapScreen A).points l, fun l => do let A ← A; (gapScreen A).test l⟩

def few (leg : Bool) : Body where
  St := Option RectIndex
  birth _ := return none
  event B _ _ _ log k := if k ≤ B.G.N.S then do
      let f ← B.freshT leg log
      return some f.2
    else return none
  screen B s log _ := match s with
    | some A => gapScreen A
    | none => lateScreen (do let f ← B.freshT leg log; return f.2)

/-! ### Many points -/

/-- The live maxima of the only term of a group: sites and ends are `d … e`; the kept sites are `h - 1` for the heights `h` of its points, and `e`. -/
def coldOneT (n : ℕ) (d e i₀ i₁ : ℤ) (Z : List PaperText.Below.Pt) (f a : Entry) : Steps (Old (Vec × Sw)) := do
  let hs ← mapL (fun c : PaperText.Below.Pt => c.2 - 1) Z
  let hs ← sortT (fun x y => decide (x ≤ y)) hs
  let hs ← appendL hs [e]
  coldOrdT (lg n) ⟨d, e, d, e⟩ i₀ i₁ hs f a

/-- The scores of an empty slab. -/
def voidEntry (n : ℕ) : Entry := fun x z => return if x ≤ z then 0 else -Om n * (x - z)
def voidSide (n : ℕ) : Side := ⟨voidEntry n, voidEntry n, calmScreen, fun _ => return some 0⟩

/-- **The view of a group with a single term**, the leaf with the whole range; `k`: the events that concern the group. -/
def oneView (I : Place) (m k : ℕ) (s l : Side) : GView where
  all := return [0]
  term j := return if j = 0 then some ⟨⟨I.d, I.e, I.d, I.e⟩, true, .ord s, [], 1, m⟩ else none
  ends _ := return [0]
  sites _ := return [0]
  marked := return if k = 0 then [] else [0]
  legs := l

/-- One group: the transfer, the legs of its sources, the live maxima, and the number of its points. -/
structure Grp (T G : SMaker) where
  t : Chair T
  l : Option (Chair G)
  old : Old (Vec × Sw)
  m : ℕ

structure MSt (T G : SMaker) where
  C : CalcData
  gs : Array (Grp T G)

variable {T G : SMaker}

/-- Birth of the group `f + 1` with the points `Z`. -/
def grpT (T G : SMaker) (leg : Bool) (B : Base) (C : CalcData) (f : ℕ) (Z : List PaperText.Below.Pt) : Steps (Grp T G) := do
  let g₁ ← seatGivenT B.G C f Z false
  let t ← chairT T g₁
  let l ← if leg then (do
    let g₂ ← seatGivenT B.G C f Z true
    let l ← chairT G g₂
    return some l) else (do tick; return none)
  let o ← coldOneT B.G.sd.n B.G.I.d B.G.I.e (C.fst f) C.i₁ Z (B.read (C.cut f)) (T.side t.s).old
  let m ← lenL Z
  return ⟨t, l, o, m⟩

/-- Births of the groups `f + 1, …`. -/
def grpsT (T G : SMaker) (leg : Bool) (B : Base) (C : CalcData) : ℕ → List (List PaperText.Below.Pt) → Steps (List (Grp T G))
  | _, [] => do tick; return []
  | f, Z :: Zs => do
    let x ← grpT T G leg B C f Z
    let r ← grpsT T G leg B C (f + 1) Zs
    return x :: r

def Grp.step (B : Base) (D : ℕ) (c : Cmd) (x : Grp T G) : Steps (Grp T G) := do
  let t ← x.t.step B.G.sd B.G.I.g D c
  match x.l with
  | some l => let l ← l.step B.G.sd B.G.I.g D c; return { x with t := t, l := some l }
  | none => tick; return { x with t := t }

def Grp.legs (x : Grp T G) : Side := match x.l with
  | some l => l.side
  | none => idleSide

def Grp.view (I : Place) (x : Grp T G) : GView := oneView I x.m x.t.k x.t.side x.legs

/-- The group `f = 1 … t`. -/
def MSt.view (s : MSt T G) (I : Place) (f : ℕ) : GView := match s.gs[f - 1]? with
  | some x => x.view I
  | none => idleG.view ()

def MSt.parts (s : MSt T G) (leg : Bool) (B : Base) : Parts where
  group := s.view B.G.I
  enter f := if f = 0 then (if leg then idleSide else voidSide B.G.sd.n) else if leg then (s.view B.G.I f).legs else idleSide

/-- A solver that is never asked. -/
def noOld : Old (Vec × Sw) := ⟨fun _ => ⟨fun _ _ => return (0, 0, 0), fun v _ _ _ => return v⟩, fun _ => do let v ← Vec.start 0 0; return (v, .nil), fun _ _ => return 0, fun _ _ => return 0⟩

/-- "The desk for `τ₀`". -/
def MSt.desk (s : MSt T G) (B : Base) : Desk (Vec × Sw) where
  prof f := B.read (s.C.cut f)
  live f _ := match s.gs[f - 1]? with
    | some x => x.old
    | none => noOld
  site _ _ _ := noOld
  pivot _ _ _ := noOld
  edge _ _ _ _ _ _ _ := return (0, 0)

def many (V : Solvers) (leg : Bool) (T G : SMaker) : Body where
  St := MSt T G
  birth B := do
    let r ← cutT B.G.N.g B.G.I B.G.Z leg B.G.src B.r₀ B.r₁
    let gs ← grpsT T G leg B r.1 0 r.2
    let gs ← toArrayL gs
    return ⟨r.1, gs⟩
  event B s D v _ _ := do
    let gs ← stepsT (Grp.step B D (.event v)) s.gs.toList
    let gs ← toArrayL gs
    return { s with gs := gs }
  screen B s _ k := V.screen B.G.sd.n s.C B.G.I.d B.G.I.e (s.desk B) (s.parts leg B) k

/-! ### The recursion on the points -/

/-- One of two structures, chosen at the birth. -/
def choose (p : Given → Steps Bool) (A A' : SMaker) : SMaker where
  State := A.State ⊕ A'.State
  birth G := do
    let b ← p G
    if b then do let s ← A.birth G; return .inl s
    else do let s ← A'.birth G; return .inr s
  act s D c := match s with
    | .inl s => do let s ← A.act s D c; return .inl s
    | .inr s => do let s ← A'.act s D c; return .inr s
  side s := match s with
    | .inl s => A.side s
    | .inr s => A'.side s

def noSourceT (leg : Bool) (G : Given) : Steps Bool := do tick; return leg && G.src.isEmpty
def fewT (G : Given) : Steps Bool := do let m ← lenL G.Z; return decide (m ≤ G.N.S)

/-- **For at most `g ^ h` points.** -/
def fixS (V : Solvers) : ℕ → Bool → SMaker
  | 0, leg => choose (noSourceT leg) idleS (dated leg (few leg))
  | h + 1, leg => choose (noSourceT leg) idleS (choose fewT (dated leg (few leg)) (dated leg (many V leg (fixS V h false) (fixS V h true))))

/-- **lem:fixed**: the number of levels is that of the numbers. -/
def fixed (V : Solvers) (leg : Bool) : SMaker where
  State := Σ h : ℕ, (fixS V h leg).State
  birth G := do
    let s ← (fixS V G.N.h leg).birth G
    return ⟨G.N.h, s⟩
  act s D c := do
    let s' ← (fixS V s.1 leg).act s.2 D c
    return ⟨s.1, s'⟩
  side s := (fixS V s.1 leg).side s.2

def fixLeg : SMaker := fixed solvers true
def fixTrans : SMaker := fixed solvers false

end RangeLIS.Short.Fixed
