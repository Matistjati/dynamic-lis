module

public import RangeLIS.BelowHalf.RouteTools
public import RangeLIS.BelowHalf.RouteCuts
public import RangeLIS.BelowHalf.RouteDuoGood

/-!
# Range LIS with both operations below `√n`, 7 and: a high rectangle of the outer partition (programs, invariant)

`highOps`: the layers of the term (`layersS`, with the words of the run) and for each layer two families of routes on two levels (`RouteHighDefs.lean`), pieces of width at most `T ^ 2` that live for `T` own edits.

* `FamAt`: one family of a layer, on both levels, is right at the date `t`. `o = true`: on the reflected grid. All pieces are younger than `T`; there are at most `R ^ 3` sources and `26 R` main
  pieces, and fewer than `R ^ 2` marks strictly inside of one.
* `LayerAt`: both families of a layer with the marks `ps`.
* `highInv`: the invariant. `calm`: at most `W` phases had their point in the span since the birth; so the certificate holds at every later date, also after many phases outside of the span.
* `famPot`: what the edits since the last installations have put aside: the price of one new installation of a piece, times its age, summed over
  the pieces of both levels and divided by `T`.

The theorem is `highGood` in `HighTerm.lean`. Tests: `Tests/BelowHigh.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Kit Start Duo Layer High)
open Odds (gridN between)
open Scale (side)

variable {a c : ℕ} {E : Gear}

/-! ### Programs -/

/-- **The high terms**, for any small pieces and first vectors. -/
def highOps (E : Gear) : TermOps where
  State := High E.ρ E.γ E.ν
  build env e := do
    let Ls ← layersS env.B env.ws e.pts
    High.build (E.kit env) (E.start env) env.R env.P env.X (2 * env.n) e.term.l e.term.w e.pts Ls.2
  edit env H z up := H.push (E.kit env) (Route.four env.R) z up
  ask env H i j := H.ask (E.kit env) i j

/-! ### Potential -/

/-- `u`: one unit; `T`: the lifetime of a piece. -/
def famPot {ρ γ ν : Type} (u T : ℕ) (F : Duo ρ γ ν) : ℕ := F.debt u T / T

def layerPot {ρ γ ν : Type} (u T : ℕ) (L : Layer ρ γ ν) : ℕ := famPot u T L.fwd + famPot u T L.rot

def highPot {ρ γ ν : Type} (u T : ℕ) (H : High ρ γ ν) : ℕ := (H.layers.map (layerPot u T)).sum

/-! ### The invariant -/

/-- One unit of the tools. -/
def Tools.u (M : Tools a c E) (C : Ctx a c) : ℕ := unit M.K M.e C.n

/-- **One family with two levels is right at the date `t`**, with the heights `lo … hi` and the sources `ps`. -/
structure FamAt (M : Tools a c E) (C : Ctx a c) (o : Bool) (lo hi : ℤ) (t : ℕ) (ps : List Point) (F : Duo E.ρ E.γ E.ν) : Prop where
  is : F.Is (M.inv C) (gridN C.n) (side C.n ^ 4) 0 (wide C.f) lo hi (C.past o t) (C.frames lo hi (((side C.n ^ 4) ^ 2 : ℕ) : ℤ)) ps (C.view o lo hi t)
  young : F.Young (side C.n ^ 4)
  few : ps.length ≤ side C.n ^ 3
  pieces : F.main.slabs.length ≤ 26 * side C.n
  small : F.Small (side C.n ^ 2)

/-- The marks after half a turn, again in the order northwest. -/
def Ctx.turned (C : Ctx a c) (ps : List Point) : List Point := ps.reverse.map (turnV (wide C.f) (2 * C.n))

/-- **One layer is right at the date `t`**, with the marks `ps` in the span `(l, w]`. -/
structure LayerAt (M : Tools a c E) (C : Ctx a c) (l w : ℤ) (t : ℕ) (ps : List Point) (L : Layer E.ρ E.γ E.ν) : Prop where
  fwd : FamAt M C false l w t ps L.fwd
  rot : FamAt M C true (2 * C.n - w) (2 * C.n - l) t (C.turned ps) L.rot
  inn : ∀ p ∈ ps, (0 ≤ p.1 ∧ p.1 ≤ wide C.f) ∧ l ≤ p.2 ∧ p.2 ≤ w

/-- **The invariant of a high term.** -/
structure highInv (M : Tools a c E) (C : Ctx a c) (s t : ℕ) (en : Entry) (H : (highOps E).State) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .high
  since : s ≤ t
  calm : (between C.n C.f C.zs false s t (0, en.term.l) (wide C.f, en.term.w)).length ≤ side C.n ^ 6
  axes : High.X H = wide C.f ∧ High.Y H = 2 * C.n
  layers : Route.Match (LayerAt M C en.term.l en.term.w t) (layersS 256 C.ws en.pts).val.2 (High.layers H)
  pot : φ = highPot (M.u C) (side C.n ^ 4) (show High E.ρ E.γ E.ν from H)

/-! ### Prices -/

/-- The constant: each of the at most `u` layers costs a multiple of `u`. -/
def Tools.highK (M : Tools a c E) : ℕ := 11000 * M.K ^ 2

def Tools.highE (M : Tools a c E) : ℕ := 2 * M.e

theorem Tools.high_unit (M : Tools a c E) (C : Ctx a c) : unit M.highK M.highE C.n = 11000 * M.u C ^ 2 := by
  unfold unit Tools.highK Tools.highE Tools.u unit; ring

end RangeLIS.BelowHalf.Frame
