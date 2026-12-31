import RangeLIS.Curve.OLifeGood
import RangeLIS.Curve.OMove
import RangeLIS.Curve.EDivide
import RangeLIS.Curve.IClaims

/-!
# D5 and O1–O4 for one low crossing through its life: the programs (definitions only)

**Paper:** `lem:low-step`, `lem:artificial`, `lem:family`, `lem:low-life`, `lem:divider`, `lem:opening`.

Source: D5, O2–O4.  A crossing `C` of a group with the place `I`: names `a = r₁ … μ = c₁`, exits `μ … b = c₂`.  Its groups are programs `A` of the induction hypothesis: those of the forward row are slabs of `I` with the labels `a … b`, those of the turned row slabs of the turned grid with the labels `n - μ … n - a`.

* `bornT`: "It is divided by `F` in the slots": `divideT` for both rows; the births of the groups; the first opening.
* `eventT`: "update physical children before their parent": the event goes to its group of the forward row and, if it is below `μ`, to its group of the turned row; after `H` events a new opening.
* `openT`: "a private direct work" of all groups at the present date, (20), the comparison with the last opening (O4), and then the new family for every group, with the versions of its own searches.
* `acrossT`: (21) in one period, and O4 for two periods.  `valuesT`, `grabT`, `lastT`, `keptT`: the other fields of `FlatTerm`.
* The retirement needs no program: the states stay as they are.

**What a group is lent**: `Cross.lent`: the direct stores of the families at the entrance and behind the group, for the opening with the asked date.
**Depth.**  `L` is the logarithm of the group (`bits n`): all searches have `2 ^ L > 4 n + 4` places.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Pass (Desk walkT)
open RangeLIS.PaperText.Below (Ev turnPt)
open DynLIS.CubeBlock (K3.first K3.last)

variable {σ : Type}

/-! ### Searches of the turned grid in local coordinates -/

def TermOps.move (δ : ℤ) (O : TermOps σ) : TermOps σ := ⟨O.x₀ - δ, O.x₁ - δ, O.z₀ - δ, O.z₁ - δ, O.start, fun s x => O.bump s (x + δ), fun s j => O.offer s (j + δ)⟩

/-- All heights `δ` lower. -/
def Block.move (δ : ℤ) (B : Block σ) : Block σ := ⟨B.N, fun k => (B.term k).move δ, fun j => B.ends (j + δ), fun x => B.across (x + δ)⟩

/-! ### The state -/

/-- One group: its place in the grid and the state of its program. -/
structure Kid (A : Maker) where
  I : Ind.Place
  st : A.State

/-- What is kept of one opening: its date; the direct stores of the families at all cuts of the turned and of the forward row, the last one included; the last family; the crossing as signed rectangles; and the comparison with the opening before. -/
structure Begin where
  date : ℕ
  back : Array Sweep
  front : Array Sweep
  exit : Sweep
  rects : List Rect
  diff : RectIndex

/-- **The state of a low crossing.**  `H`: events in a period; `run`: events since the last opening; `m`: number of openings. -/
structure Cross (A : Maker) where
  X : ℕ
  n : ℕ
  a : ℤ
  μ : ℤ
  b : ℤ
  L : ℕ
  H : ℕ
  g : ℕ
  g' : ℕ
  fwd : Table (Kid A)
  bwd : Table (Kid A)
  run : ℕ
  m : ℕ
  opens : Table Begin

variable {A : Maker}

namespace Cross

variable (x : Cross A)

/-- The heights of the turned grid begin here. -/
def δ : ℤ := x.n - x.μ

def kids (back : Bool) : Table (Kid A) := if back then x.bwd else x.fwd
def arity (back : Bool) : ℕ := if back then x.g' else x.g

/-- The number of the last opening until the date `t`. -/
def atT (t : ℕ) : Steps ℕ := do
  let k ← K3.last 0 ((x.m : ℤ) - 1) fun k => do
    let o ← x.opens.get k
    return match o with
      | none => false
      | some o => decide (o.date ≤ t)
  return k.toNat

/-- The direct store at the cut `k` of a row, for the opening of the date `π`. -/
def storeT (back : Bool) (k π : ℕ) : Steps (Option Sweep) := do
  let j ← x.atT π
  let o ← x.opens.get j
  return match o with
    | none => none
    | some o => (if back then o.back else o.front)[k]?

/-- The profile there, in the coordinates of the grid. -/
def profileT (back : Bool) (k π : ℕ) : Entry := fun i v => do
  let S ← x.storeT back k π
  match S with
  | none => return 0
  | some S => famReadT S i (if back then v - x.δ else v)

/-- **What the group `k` is lent.** -/
def lent (back : Bool) (k : ℕ) : Lent where
  n₀ := if back then 0 else x.a
  n₁ := if back then 0 else x.μ
  low _ := return if back then x.δ else x.a
  read := x.profileT back k
  out := x.profileT back (k + 1)

end Cross

/-! ### Tables as lists -/

/-- The members `0 … k-1` in front of the list. -/
def allT {α : Type} (T : Table α) : ℕ → List α → Steps (List α)
  | 0, L => do tick; return L
  | k + 1, L => do
    tick
    let o ← T.get k
    match o with
    | none => allT T k L
    | some c => allT T k (c :: L)

/-- The list from the place `k` on. -/
def fillT {α : Type} : ℕ → List α → Table α → Steps (Table α)
  | _, [], T => do tick; return T
  | k, c :: L, T => do
    tick
    let T' ← T.put k c
    fillT (k + 1) L T'

/-- The members with their numbers, from `k` on. -/
def numT {α : Type} : ℕ → List α → Steps (List (ℕ × α))
  | _, [] => do tick; return []
  | k, c :: L => do
    tick
    let r ← numT (k + 1) L
    return (k, c) :: r

/-! ### The opening -/

/-- The groups of both rows, their private direct data, and (20). -/
structure View (A : Maker) where
  F : List (Kid A)
  B : List (Kid A)
  cF : List A.Cap
  cB : List A.Cap
  op : Opening Ver

namespace Cross

variable (x : Cross A)

/-- **A private opening at any date.** -/
def viewT (D : ℕ) : Steps (View A) := do
  let F ← allT x.fwd x.g []
  let B ← allT x.bwd x.g' []
  let cF ← traverseL (fun c : Kid A => A.capture c.st D) F
  let cB ← traverseL (fun c : Kid A => A.capture c.st D) B
  let bF ← mapL A.block cF
  let bB ← mapL (fun c => (A.block c).move x.δ) cB
  let o ← openT x.a x.μ x.b bB bF
  return ⟨F, B, cF, cB, o⟩

/-- Every group of a row gets its new family. -/
def tellT (back : Bool) (D : ℕ) : ℕ → List (Kid A) → List A.Cap → List (Kept Ver) → Table (Kid A) → Steps (Table (Kid A))
  | k, c :: F, C :: Cs, V :: Vs, T => do
    tick
    let s ← A.act (x.lent back k) c.st D (.open_ C V.vers)
    let T' ← T.put k ⟨c.I, s⟩
    tellT back D (k + 1) F Cs Vs T'
  | _, _, _, _, T => do tick; return T

/-- What is kept of the opening `v` at the date `D`. -/
def keepT (D : ℕ) (o : Opening Ver) : Steps Begin := do
  let sB ← mapL Kept.store o.back
  let sB' ← appendL sB [o.turn]
  let aB ← toArrayL sB'
  let sF ← mapL Kept.store o.front
  let sF' ← appendL sF [o.exit]
  let aF ← toArrayL sF'
  let q ← x.opens.get ((x.m - 1 : ℕ) : ℤ)
  let d ← periodT x.a x.μ x.b (match q with | none => o.rects | some q => q.rects) o.rects
  return ⟨D, aB, aF, o.exit, o.rects, d⟩

/-- **An opening at the present date.** -/
def openT (D : ℕ) : Steps (Cross A) := do
  let v ← x.viewT D
  let o ← x.keepT D v.op
  let T ← x.opens.put x.m o
  let y : Cross A := { x with opens := T, m := x.m + 1, run := 0 }
  let F ← y.tellT false D 0 v.F v.cF v.op.front y.fwd
  let B ← y.tellT true D 0 v.B v.cB v.op.back y.bwd
  return { y with fwd := F, bwd := B }

/-! ### Events -/

/-- The event `v`, in the coordinates of the row, to the group of its slot. -/
def sendT (back : Bool) (D : ℕ) (v : Ev) : Steps (Table (Kid A)) := do
  let T := x.kids back
  let k ← K3.first 0 ((x.arity back : ℤ) - 1) fun k => do
    let o ← T.get k
    return match o with
      | none => true
      | some c => decide (v.c.1 ≤ c.I.b)
  let o ← T.get k
  match o with
  | none => return T
  | some c => do
    let s ← A.act (x.lent back k.toNat) c.st D (.event v)
    T.put k ⟨c.I, s⟩

/-- **An event** of the crossing: a height in `(a, b]`. -/
def eventT (D : ℕ) (v : Ev) : Steps (Cross A) := do
  tick
  let F ← x.sendT false D v
  let B ← (if v.c.2 ≤ x.μ then x.sendT true D (v.turn x.X x.n) else pure x.bwd : Steps (Table (Kid A)))
  let y : Cross A := { x with fwd := F, bwd := B, run := x.run + 1 }
  if y.H ≤ y.run then y.openT D else return y

end Cross

/-! ### The birth -/

/-- Turned points, in the order of the turned slots. -/
def turnPtsT (X n : ℤ) : List PaperText.Below.Pt → List PaperText.Below.Pt → Steps (List PaperText.Below.Pt)
  | [], A => do tick; return A
  | c :: L, A => do tick; turnPtsT X n L (turnPt X n c :: A)

/-- The births of the groups of a row: orientation `o`, labels `d … e`. -/
def kidsT (A : Maker) (sd : Seed) (o : Bool) (d e : ℤ) (D : ℕ) (R : List Rates.Range) : Steps (List (Kid A)) :=
  traverseL (fun r : Rates.Range => do
    let s ← A.birth sd (⟨o, r.a, r.b, d, e, D⟩ : Ind.Place) r.pts
    return (⟨⟨o, r.a, r.b, d, e, D⟩, s⟩ : Kid A)) R

/-- `⌈D y⌉` for `p = S² y` records. -/
def period (N : Ind.Num) (p : ℕ) : ℕ := (N.D * p + N.S ^ 2 - 1) / N.S ^ 2

/-- **The birth at the date `D`.**  `Z`: the points of the slab of `I` with a height in `(r₁, c₂]`, in the order of their slots; `p`: the records of the generation. -/
def bornT (A : Maker) (N : Ind.Num) (sd : Seed) (L p : ℕ) (I : Ind.Place) (C : Box) (D : ℕ) (Z : List PaperText.Below.Pt) : Steps (Cross A) := do
  let R ← Rates.divideT N.S N.L p I.a I.b Z
  let Z₁ ← filterL (fun c : PaperText.Below.Pt => decide (c.2 ≤ C.c₁)) Z
  let Z' ← turnPtsT sd.X sd.n Z₁ []
  let R' ← Rates.divideT N.S N.L p (sd.X - I.b) (sd.X - I.a) Z'
  let F ← kidsT A sd I.g C.r₁ C.c₂ D R
  let B ← kidsT A sd (!I.g) (sd.n - C.c₁) (sd.n - C.r₁) D R'
  let g ← lenL F
  let g' ← lenL B
  let T₀ ← Table.start 0 g
  let T ← fillT 0 F T₀
  let T₀' ← Table.start 0 g'
  let T' ← fillT 0 B T₀'
  let O ← Table.start 0 (p + 1)
  let x : Cross A := ⟨sd.X, sd.n, C.r₁, C.c₁, C.c₂, L, period N p, g, g', T, T', 0, 0, O⟩
  x.openT D

/-! ### Two dates -/

/-- A desk for no group. -/
def noDesk {ν : Type} : Desk ν := ⟨fun _ => return [], fun _ => return [], fun _ _ => return 0, sumScreen []⟩

/-- A screen that is built when it is asked. -/
def lateScreen (p : Steps Screen) : Screen where
  points B := do
    let Q ← p
    Q.points B
  test B := do
    let Q ← p
    Q.test B

/-- The comparisons of the openings `k … k + c - 1` with the ones before them. -/
def diffsT (T : Table Begin) (k : ℕ) : ℕ → Steps (List RectIndex)
  | 0 => do tick; return []
  | c + 1 => do
    tick
    let o ← T.get k
    let r ← diffsT T (k + 1) c
    return match o with
      | none => r
      | some o => o.diff :: r

namespace Cross

variable (x : Cross A)

/-- **(21)** for two dates `s ≤ t` in the period of the opening `j`. -/
def partT (j s t : ℕ) : Steps Screen := do
  let o ← x.opens.get j
  match o with
  | none => return sumScreen []
  | some o => do
    let F ← allT x.fwd x.g []
    let F ← toArrayL F
    let B ← allT x.bwd x.g' []
    let E ← numT 0 B
    let b₀ ← mapL (fun e : ℕ × Kid A => (A.desk (x.lent true e.1) e.2.st o.date s).move x.δ) E
    let b₁ ← mapL (fun e : ℕ × Kid A => (A.desk (x.lent true e.1) e.2.st o.date t).move x.δ) E
    let desk : Bool → ℕ → Desk (Notes ℕ) := fun d k => match F[k]? with
      | none => noDesk
      | some c => A.desk (x.lent false k) c.st o.date (if d then t else s)
    let raw : ℕ → List (Case (Notes ℕ)) → Steps (List Bool) := fun k W => match F[k]? with
      | none => return []
      | some c => A.test c.st s t W
    lowScreenT x.L x.g x.L x.L x.a x.μ x.b (fun d => if d then b₁ else b₀) (fun Qs => walkT (fun d => lowCrew x.a x.b (Qs d) x.L (desk d)) (fun _ => return x.a) (fun _ => famReadT o.exit) x.g x.L x.L) raw

def dateT (j : ℕ) : Steps ℕ := do
  let o ← x.opens.get j
  return match o with
    | none => 0
    | some o => o.date

/-- **Any two dates `s ≤ t` of the life** (O4). -/
def acrossT (s t : ℕ) : Steps Screen := do
  let i ← x.atT s
  let j ← x.atT t
  if i = j then x.partT i s t
  else do
    let v ← x.dateT (i + 1)
    let u ← x.dateT j
    let Q ← x.partT i s v
    let M ← diffsT x.opens (i + 2) (j - (i + 1))
    let Q' ← x.partT j u t
    let R ← mapL RectIndex.testT M
    return addScreen (addScreen Q (sumScreen R)) Q'

/-- `FlatTerm.across`. -/
def across (s t : ℕ) : Screen := lateScreen (x.acrossT s t)

/-- `FlatTerm.values`: the opening, and the difference since then. -/
def valuesT (t : ℕ) (W : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let j ← x.atT t
  let o ← x.opens.get j
  match o with
  | none => return []
  | some o => do
    let Q ← x.partT j o.date t
    lowPointsT (famReadT o.exit) Q W

/-- `FlatTerm.grab`: the private opening; `famReadT` reads it. -/
def grabT (t : ℕ) : Steps Sweep := do
  let v ← x.viewT t
  return v.op.exit

/-- `FlatTerm.kept`: the last opening until `t`, and its entries. -/
def lastT (t : ℕ) : Steps ℕ := do
  let j ← x.atT t
  x.dateT j

def keptT (v : ℕ) : Entry := fun i j => do
  let k ← x.atT v
  let o ← x.opens.get k
  match o with
  | none => return 0
  | some o => famReadT o.exit i j

end Cross

end RangeLIS.Curve.Low
