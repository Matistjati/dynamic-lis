import RangeLIS.Curve.PCellMove

/-!
# D4, one high cell: what it offers (definitions only)

**Paper:** `lem:high-step`.

`highTool A : HighTool A` is the program for `Ind.Tools.high`.

| field of `HighTerm` | program |
|---|---|
| `stand` | `Layer.stand`: `Adopted.index` from R1, `Adopted.near` from P6 (`Flank.screen`) inside a period, `Adopted.now` from the direct reads at the adoption and P6, the trees of T2 |
| `geo` | `Cell.pts`, the marks |
| `stay` | `Lay.fix` at the birth, `Cell.fin` at the closing date |
| `grab` | `Layer.grabT` |
| `turned` | `Cell.turned` |

The layers of the cell are a list.  `mark`, each program of `stay` and each entry of `leg` walk to the layer `γ` with `nthT` and pay for the walk (at most `W.Q + 1` steps).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)

variable {A : Maker}

/-- The screen of the leg of `L` between two dates of the period from `π` on, in the coordinates of the cell: starts × pivots, or pivots × terminals (`two`). -/
def Layer.legScreen (L : Layer A) (fx : Fix) (two : Bool) (π u t : ℕ) : Screen :=
  if two then L.two.screen fx.b π u t else ((L.one.screen fx.b π u t).move fx.sd.n).back

/-- **One leg of a layer through its adoptions**, for T2. -/
def Layer.leg (L : Layer A) (fx : Fix) (two : Bool) : Adopted :=
  let F := if two then L.two else L.one
  { find := F.log.find
    date := fun i => do
      let v ← F.log.get i
      return (v.map Prod.fst).getD 0
    index := fun i b => do
      let v ← F.log.get (i + 1)
      match v.bind fun v => v.2.index with
      | none => return none
      | some X => X.testT b
    now := fun s B => do
      let π ← F.sinceT s
      let a ← traverseL (fun x : ℤ × ℤ => (if two then L.readC fx π else L.readA fx π) x.1 x.2) B
      let g ← (L.legScreen fx two π π s).points B
      zipT (fun a g : ℤ => a + g) a g
    near := fun u t B => do
      let π ← F.sinceT u
      (L.legScreen fx two π u t).test B }

/-- **The layer number `γ` through its life**, for T2.  `d`: enough halvings for `0 … n`, one subtraction from the stored number `fx.b = bits n` (`halvings`, KPickMain). -/
def Layer.stand (L : Layer A) (fx : Fix) (γ : ℕ) : StandLayer where
  p₀ := 0
  p₁ := L.lay.last
  d := fx.b - 6
  A := L.leg fx false
  C := L.leg fx true
  rA := L.readA fx
  rC := L.readC fx
  end_ := L.lay.end_
  tree a s v := do
    let o ← L.trees.at_ v
    return match o with
      | some T => T.at_ a s
      | none => .one 0 0
  id := γ

/-- A solver without a pivot. -/
def noFixed : Fixed := ⟨0, -1, 0, fun _ => return 0, fun _ => return 0, fun _ _ _ _ => return (0, 0)⟩

/-- **The solver `F` that lies in a list**: each program first walks to it (`o`).  The three numbers `p₀`, `p₁`, `d` are no programs: `atT` reads them after `lo` at its first pair, whose walk pays for them; T3 returns at once on an empty list (`TermKit.sideT`). -/
def foundT (F : Fixed) (o : Steps (Option Fixed)) : Fixed :=
  { p₀ := F.p₀
    p₁ := F.p₁
    d := F.d
    lo := fun x => do
      let F ← o
      (F.getD noFixed).lo x
    hi := fun j => do
      let F ← o
      (F.getD noFixed).hi j
    ask := fun x j l r => do
      let F ← o
      (F.getD noFixed).ask x j l r }

/-- The walk to the solver of the layer `γ`: at the closing date (`s`) or at the birth. -/
def Cell.fixT (c : Cell A) (γ : ℕ) (s : Bool) : Steps (Option Fixed) :=
  if s then Little.nthT c.fin γ else do
    let l ← Little.nthT c.lays γ
    return l.map fun l => l.lay.fix

/-- No entries. -/
def noEntry : Entry × Entry := (fun _ _ => return 0, fun _ _ => return 0)

/-- **What a high cell of a large crossing offers.** -/
def kit (A : Maker) : HighKit (Cell A) where
  Grab := List (Entry × Entry)
  stand c := c.lays.mapIdx fun γ l => l.stand c.fx γ
  stay c γ s := foundT (if s then c.fin.getD γ noFixed else (c.lays[γ]?.map fun l => l.lay.fix).getD noFixed) (c.fixT γ s)
  mark c γ q := do
    let l ← Little.nthT c.lays γ
    tick
    return (l.map fun l => l.lay.ps.getD q.toNat (0, 0)).getD (0, 0)
  pts := ptsT
  grab c t := traverseL (fun l => l.grabT c.fx t) c.lays
  leg G γ :=
    (fun x a => do
      let r ← Little.nthT G γ
      (r.getD noEntry).1 x a,
     fun a j => do
      let r ← Little.nthT G γ
      (r.getD noEntry).2 a j)
  turned c := c.turned

/-- **D4, one high cell of a large crossing**, with the groups `A` of the next level in its layers. -/
def highTool (A : Maker) : HighTool A where
  St := Cell A
  birth := birthT
  event _ D v c := eventT D v c
  close _ D c := closeT D c
  kit := kit A

end RangeLIS.Curve.Ind.Tall
