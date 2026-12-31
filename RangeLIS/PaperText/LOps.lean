import RangeLIS.PaperText.LHist
import RangeLIS.PaperText.LPair

/-!
# The whole program of `thm:below` for any small piece, any leaves and any file (programs only)

`textAll srv leaf O K e a c` is one counted program:

* `srv`: the file of `lem:file` with the operations on the array.  It gets the index for the grid and tells it the events of each assignment.
* the index (`Frame.index`, library): the random numbers, the copy of the slots, the epochs, and the limits with the stopping rule (*All outcomes*).
* an epoch (`epochA`): `partS` finds the outer terms, with their spans and the points of each, `P = S²`, `V = H` (*Epoch*); an event goes to each term whose span contains its height; a query goes to the term of its pair (`findS`).
* `leaf`: the leaves.  `highA O`: a high rectangle, its layers and the two routes of each layer.  `lowA O`: a low rectangle, its division, both routes and `Save`.  `O` is the small piece of `lem:piece`.

`highA` and `lowA` are `highW` and `lowW` (`FWholeOps.lean`) with two changes: any small piece, and **slots in steps of one** inside of the rectangles.  So the division is that of `lem:tiling`, with `R` and `X ≤ 12RS²`.
The file and the partition count slots in steps of two; a rectangle halves the slots of the points and pivots that it gets, and pays for each list.
-/

namespace RangeLIS.PaperText.Below.All
open RangeLIS.Steps
open RangeLIS.BelowHalf (Service Index layersS)
open RangeLIS.BelowHalf.Route (four)
open RangeLIS.BelowHalf.Piece (PieceOps)
open RangeLIS.BelowHalf.Frame (Env TermOps EpochOps epochOps joinT index)
open RangeLIS.BelowHalf.Odds (gridN)

variable {ι γ τ ν : Type}

/-- The small pieces of the text, of size `S = R⁴`. -/
def kitE (O : PieceOps ι γ τ ν) (env : Env) := kitG O (gridN env.n) (four env.R) env.ws

/-- The last slot `X` of the text; `env.X = 2X` is the last slot of the library. -/
def lastS (env : Env) : ℤ := ((env.X / 2 : ℕ) : ℤ)

/-- The two routes of one layer: "the pivots are the sources of a route for the second legs, and the turned pivots are the sources of a route in the turned grid for the first legs." -/
def layerA (O : PieceOps ι γ τ ν) (env : Env) (l w : ℤ) (Z vs : List Pt) : Steps (TPair Twin (VerO ι γ) (NmO ν)) := do
  let us ← mapL half vs
  twoT (kitE O env) (staticT (gridN env.n)) env.R (four env.R) ((2 * env.n : ℕ) : ℤ) l w (lastS env) us Z

/-- **A high rectangle** (a section of an earlier version of the text).  "For each layer we need the legs … of all its pivots": the layers from the points of the rectangle, and both routes of each layer.  An event goes to both routes of each layer.  "a query is the best offer of all pivots".
The state is the span and the two routes of each layer. -/
def highA (O : PieceOps ι γ τ ν) : TermOps where
  State := (ℤ × ℤ) × List (TPair Twin (VerO ι γ) (NmO ν))
  build env e := do
    let L ← layersS env.B env.ws e.pts
    let Z ← mapL half e.pts
    let rows ← traverseL (layerA O env e.term.l e.term.w Z) L.2
    return ((e.term.l, e.term.w), rows)
  edit env s z up := do
    let rows ← traverseL (fun p => twoEv (kitE O env) (four env.R) ((2 * env.n : ℕ) : ℤ) s.1.1 s.1.2 (lastS env) p (half z) up) s.2
    return (s.1, rows)
  ask env s x z := askRows (kitE O env) ((2 * env.n : ℕ) : ℤ) x z s.2 0

/-- **A low rectangle** (a section of an earlier version of the text): the division for a single source in slot `0`, the forward and the backward route, `Save`; the log and `Save` after `G = R³` events; `LowQuery`.  `μ = v` is the first end. -/
def lowA (O : PieceOps ι γ τ ν) : TermOps where
  State := LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)
  build env e := do
    let Z ← mapL half e.pts
    lowT (kitE O env) (staticT (gridN env.n)) env.R (four env.R) (env.R * env.R * env.R) (lastS env) ((2 * env.n : ℕ) : ℤ) e.term.l e.term.v e.term.w Z
  edit env s z up := do
    let L ← eventL (kitE O env) s.1 s.2 ⟨half z, up⟩
    return (s.1, L)
  ask env s x z := queryT (kitE O env) s.1.x₁ s.2 x z

/-- **An epoch**: the outer partition with a structure for each term. -/
def epochA (leaf : TermOps) (O : PieceOps ι γ τ ν) : EpochOps := epochOps (joinT leaf (lowA O) (highA O))

/-- **The whole program.**  `a`: at most `n^a` operations; `c`: the error is at most `n^(-c)`; `K`, `e`: the constant and the power of the logarithm in the limits. -/
def textAll (srv : Index (List Bool) → Service (List Bool)) (leaf : TermOps) (O : PieceOps ι γ τ ν) (K e a c : ℕ) : Service (List Bool) :=
  srv (index (epochA leaf O) K e a c)

end RangeLIS.PaperText.Below.All
