import RangeLIS.Curve.PCellDefs

/-!
# D4, one high cell: the birth (definitions only)

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| B3: one layer for each random integer, of points of one rank, none if it has too many | `layersS` of paper 2, with `256 L⁶` bins; an empty draw is replaced (`Little.fullT`) |
| D3, "partition its slots at birth into consecutive ranges with at most `⌊S² max(1, y/A)/4⌋` initial points" | `divideT` with `A = N.G`, once for each flank |
| P5, the starting trees; "extending over gaps" | `Pass.layerT`; the first source of a cut by bisection on the slots |
| D4, "Use one paper 2, static scores, construction on the actual span at birth in each orientation" | `legsReadT`: one structure for each flank |
| "Each source in an incident family starts at its true height" | `Flank.lend`; the first family of a group is exposed at its birth, without changes |
| D6, "At birth with a known set of names, first build independent geometry and static profiles" | the order in `flankT`: tree, ways, zero changes, then the groups |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (turnPt turnV)
open RangeLIS.BelowHalf (layersS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeBlock.K3 (first last)

variable {A : Maker}

/-! ### Listing a tree of rows -/

/-- The roles `r k₀, …, r (k₀ + k - 1)` in front of `R`. -/
def upT (r : ℕ → Role) (k₀ : ℕ) : ℕ → List Role → Steps (List Role)
  | 0, R => do tick; return R
  | k + 1, R => do tick; upT r k₀ k (r (k₀ + k) :: R)

/-- `f 0, …, f (k-1)`, each in front of the later ones. -/
def eachUpT (f : ℕ → List Role → Steps (List Role)) : ℕ → List Role → Steps (List Role)
  | 0, R => do tick; return R
  | k + 1, R => do
    tick
    let R' ← f k R
    eachUpT f k R'

/-- **All roles** (`Nest.roles`) in front of `R`. -/
def rolesT : {m : ℕ} → Pass.Nest m → List Role → Steps (List Role)
  | _, .zero, R => do tick; return R
  | _, .row _ g cut a n₁ id kid, R => do
    tick
    let R' ← eachUpT (fun k L => rolesT (kid k) L) (g + 1) R
    upT (Pass.roleOf cut a n₁ id) 0 g R'

/-- **The route** of the name `i` (`Nest.route`) in front of `R`; the cut where `i` begins by bisection. -/
def routeT (b : ℕ) (i : ℤ) : {m : ℕ} → Pass.Nest m → List Role → Steps (List Role)
  | _, .zero, R => do tick; return R
  | _, .row _ g cut a n₁ id kid, R => do
    tick
    let k ← Pass.leastT (fun k => -a k) (-i) b 0 g
    let R' ← upT (Pass.roleOf cut a n₁ id) k (g - k) R
    routeT b i (kid k) R'

/-! ### Small programs -/

/-- The least `t` with `r ≤ F ^ t`, from `q = F ^ t` on. -/
def towerT (F r : ℕ) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, t, _ => do tick; return t
  | f + 1, t, q => do
    tick
    if r ≤ q then return t else towerT F r f (t + 1) (F * q)

/-- `k` points from number `i` on. -/
def segT (P : Array Point) : ℕ → ℕ → Steps (List Point)
  | 0, _ => do tick; return []
  | k + 1, i => do
    tick
    let r ← segT P k (i + 1)
    return P.getD i (0, 0) :: r

/-- The points with slots in `(x, y]`; `P` has the order of the slots. -/
def sliceT (P : Array Point) (x y : ℤ) : Steps (List Point) := do
  let i ← first 0 ((P.size : ℤ) - 1) fun k => return decide (x < (P.getD k.toNat (0, 0)).1)
  let j ← first 0 ((P.size : ℤ) - 1) fun k => return decide (y < (P.getD k.toNat (0, 0)).1)
  segT P (j - i).toNat i.toNat

/-! ### One flank -/

/-- The way of a name, from its slot on. -/
def trailT (b : ℕ) {m : ℕ} (N : Pass.Nest m) (s i : ℤ) : Steps Trail := do
  let R ← routeT b i N []
  let C ← mapL Role.y R
  let c ← toArrayL (s :: C)
  return ⟨R, c⟩

/-- The change zero at each cut of the names from `i` on. -/
def zerosT (J : Place) : ℤ → List Trail → Table (Array Stripe) → Steps (Table (Array Stripe))
  | _, [], T => do tick; return T
  | i, w :: L, T => do
    tick
    let z ← traverseL (fun _ => Stripe.zeroT J.d J.e) w.cuts.toList
    let c ← toArrayL z
    let T' ← T.put i c
    zerosT J (i + 1) L T'

/-- The group of the role `r` at its birth, with its first family. -/
def Flank.kidT (F : Flank A) (fx : Fix) (P : Array Point) (r : Role) : Steps (Kid A) := do
  let Z ← sliceT P r.x r.y
  let s ← A.birth fx.sd ⟨F.J.g, r.x, r.y, F.J.d, F.J.e, F.J.D₀⟩ Z
  let s' ← A.act (F.lend r) s F.J.D₀ (.expose [])
  return ⟨r, s'⟩

/-- The groups of these roles.  **A role without a name has no group**: no source passes it (a cut of D3 can lie before all sources). -/
def Flank.kidsT (F : Flank A) (fx : Fix) (P : Array Point) : List Role → Table (Kid A) → Steps (Table (Kid A))
  | [], K => do tick; return K
  | r :: R, K => do
    tick
    if r.q < r.p then F.kidsT fx P R K
    else do
      let k ← F.kidT fx P r
      let K' ← K.put r.id k
      F.kidsT fx P R K'

/-- **One leg at the birth of the cell**, in the place `J`: names `n₀ … n₁` with the vertices `V`, exits in use `c₀ … c₁`, static scores `S`, the points `Z` of the span by increasing slot; `p` records in the generation. -/
def flankT (fx : Fix) (p : ℕ) (J : Place) (n₀ n₁ c₀ c₁ : ℤ) (V : List Point) (S : DynLIS.CubeBlock.K4.Snap) (Z : List Point) : Steps (Flank A) := do
  let src ← toArrayL V
  let slot : ℤ → Steps ℤ := fun i => do tick; return (src.getD (i - n₀).toNat (0, 0)).1
  -- D3
  let R ← Rates.divideT fx.N.S fx.N.G p J.a J.b Z
  let C ← mapL Rates.Range.b R
  let u ← lenL C
  let cut ← Pass.tableT J.b C
  let B ← traverseL (fun c => first n₀ n₁ fun i => do let s ← slot i; return decide (s ≤ c)) C
  let a ← Pass.tableT n₀ B
  -- P5
  let t ← towerT fx.N.F (n₁ + 1 - n₀).toNat fx.b 0 1
  let N ← Pass.layerT slot fx.N.F (t + 1) J.a (u - 1) cut a n₁
  -- the ways and the static profiles
  let I ← countT (n₁ + 1 - n₀).toNat n₀
  let W ← traverseL (fun i => do let s ← slot i; trailT fx.b N s i) I
  let ways ← toArrayL W
  let T₀ ← Table.start n₀ n₁
  let T ← zerosT J n₀ W T₀
  let log ← Log.start fx.sd.n J.D₀ (⟨T, [], none⟩ : Ver)
  let evs ← Log.start fx.sd.n J.D₀ (0 : ℤ)
  let K₀ ← Table.start 0 (2 * (n₁ + 1 - n₀) + u)
  let F : Flank A := ⟨J, n₀, n₁, c₀, c₁, src, S, _, N, ways, K₀, log, evs⟩
  -- the groups
  let P ← toArrayL Z
  let Q ← rolesT N []
  let K ← F.kidsT fx P Q K₀
  return { F with kids := K }

/-! ### One layer -/

/-- What does not change in a layer, as `Little.layBuildT` makes it. -/
def layT (a b : ℤ) (z : Box) (Z P : List Point) : Steps Lay := do
  let ps ← toArrayL P
  let h : ℤ → ℤ := fun p => (ps.getD p.toNat (0, 0)).2
  let x₀ ← first 0 ((ps.size : ℤ) - 1) fun p => return decide (z.r₁ ≤ h p)
  let x₁ ← first 0 ((ps.size : ℤ) - 1) fun p => return decide (z.r₂ ≤ h p)
  let z₀ ← last 0 ((ps.size : ℤ) - 1) fun p => return decide (h p ≤ z.c₁)
  let z₁ ← last 0 ((ps.size : ℤ) - 1) fun p => return decide (h p ≤ z.c₂)
  let F ← fixedT a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ Z P
  return ⟨ps, x₀, x₁, z₀, z₁, F⟩

namespace Layer

variable (L : Layer A) (fx : Fix)

/-- The first leg at the last adoption until `s`, extended. -/
def readA (s : ℕ) : Entry := extA (fun x p => L.one.scoreT s L.one.J.b (-p) (fx.sd.n - x)) L.lay.htT (slope fx)

/-- The second leg at the last adoption until `s`, extended. -/
def readC (s : ℕ) : Entry := extC (fun p j => L.two.scoreT s L.two.J.b p j) L.lay.htT (slope fx)

end Layer

/-- The tree of T2 for one end: as `StandLayer.fromStart` (`a = false`) and `StandLayer.fromEnd` ask for it. -/
def edgeOf (z : Box) (l : Lay) (ra rc : Entry) (a s : Bool) : Steps BelowHalf.Sel.Tree :=
  if a then edgeTreeT (-l.end_ true s) (-0) (-z.r₂) (-z.r₁) (fun p => rc (-p) (ends z true s)) fun p x => ra (-x) (-p)
  else edgeTreeT (l.end_ false s) l.last z.c₁ z.c₂ (fun p => ra (ends z false s) p) rc

def treesT (z : Box) (l : Lay) (ra rc : Entry) : Steps Trees := do
  let a ← edgeOf z l ra rc false false
  let b ← edgeOf z l ra rc false true
  let c ← edgeOf z l ra rc true false
  let d ← edgeOf z l ra rc true true
  return ⟨a, b, c, d⟩

/-- The place of the second leg: the slab of the cell with the labels of its span. -/
def placeTwo (fx : Fix) (z : Box) (D : ℕ) : Place := ⟨fx.I.g, fx.I.a, fx.I.b, z.r₁, z.c₂, D⟩

/-- The place of the first leg: `(placeTwo fx z D).turn`. -/
def placeOne (fx : Fix) (z : Box) (D : ℕ) : Place := ⟨!fx.I.g, fx.sd.X - fx.I.b, fx.sd.X - fx.I.a, fx.sd.n - z.c₂, fx.sd.n - z.r₁, D⟩

/-- **One layer** with the pivots `P`, by increasing height; `Z`: the points of the span. -/
def layerT (fx : Fix) (z : Box) (p D : ℕ) (Z P : List Point) : Steps (Layer A) := do
  let l ← layT fx.I.a fx.I.b z Z P
  let S ← legsReadT fx.I.a fx.I.b z.r₁ z.c₂ Z P
  let two ← flankT fx p (placeTwo fx z D) 0 l.last z.c₁ z.c₂ P S.C Z
  let P₁ ← revT P []
  let P₂ ← mapL (turnV fx.sd.X fx.sd.n) P₁
  let Z₁ ← revT Z []
  let Z₂ ← mapL (turnPt fx.sd.X fx.sd.n) Z₁
  let one ← flankT fx p (placeOne fx z D) (-l.last) 0 (fx.sd.n - z.r₂) (fx.sd.n - z.r₁) P₂ S.A Z₂
  let L : Layer A := ⟨l, one, two, ⟨0, ⟨0, 0, 0, .nil⟩⟩⟩
  let v ← treesT z l (L.readA fx D) (L.readC fx D)
  let T ← Log.start fx.sd.n D v
  return { L with trees := T }

/-! ### The cell -/

/-- The period `⌈p / S²⌉`. -/
def period (fx : Fix) (p : ℕ) : ℕ := (p + fx.N.S ^ 2 - 1) / fx.N.S ^ 2

/-- **The birth of a high cell.** -/
def birthT (q : Plot) : Steps (Cell A) := do
  let k ← countT q.fx.sd.χ.size 0
  let ws ← mapL (fun i : ℤ => q.fx.sd.χ.getD i.toNat 0) k
  let r ← layersS (256 * q.fx.b ^ 6) ws q.pts
  let Ps ← Little.fullT r.2
  let L ← traverseL (layerT q.fx q.dom q.p q.D q.pts) Ps
  let s ← Shelf.fill q.fx.I.a q.fx.I.b q.pts
  let P ← Log.start q.fx.sd.n q.D s
  return ⟨q.fx, q.dom, period q.fx q.p, 0, L, P, [], none⟩

end RangeLIS.Curve.Ind.Tall
