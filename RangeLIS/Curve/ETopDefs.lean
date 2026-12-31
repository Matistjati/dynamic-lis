import RangeLIS.Curve.IRoot
import RangeLIS.Curve.EStatements
import RangeLIS.PaperText.QSpec
import RangeLIS.PaperText.GFileDefs
import RangeLIS.PaperText.EAnswersFile
import RangeLIS.Curve.TCellDefs

/-!
# The whole structure for the curve: the program (definitions only)

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

The file of paper 2 (`FileT`, lem:file), and for its points **one group at a time**, the root of the induction (`rootMaker`, E1), built again after `E` events.

| words of the text | here |
|---|---|
| "a deterministic file with `X ≤ 12n` slots" | `buildT`, `assignT` (`TextFile`, paper 2), unchanged |
| B3, "draw `Q` integers of `L` bits once" | `drawT`: `Sample.draws B n` words of `bits n` bits of the tape |
| "a separate copy of the slot contents in which the events are carried out one at a time" | `Frame.mirror` |
| E1, "Rebuild the whole group with fresh records after each epoch" | `openT`, at the end of `pushT` |
| E1, the query `(l, r)`: the pair `(l-1, r)` of the exterior | `curveService … .ask`: `Rates.askT` at the door of the group.  Positions of the service count from 0 |
| E5, limits: "a limit for the epoch build, a budget that grows with each assignment, a limit per query" | `Caps`: at most `V` steps in one epoch; `credit`: `V` at the beginning and `U` more at each assignment; at most `Q` steps for a query |

**When a build or an event would exceed its limit**, the group is given up for good (`live = none`), and all later answers are 0; the file and the mirror go on.  **When a query would exceed its limit**, only this query answers 0, and the state does not change.  This is as in paper 2 (`BelowHalf/Guard.lean`: `meterS`, `stopS`).  So the time bounds hold on every tape.  On a good tape no limit is reached.

**What the program is given**: the plan `P`, the exponent `B` of the sample, and numbers that are powers of `n` with real exponents (`Plan.par`, `Plan.stage`, `Caps`), as `S` is given to `tradeText`.  They depend on `n` alone.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Phase Service mirS)
open RangeLIS.BelowHalf.Frame (cellsS)
open RangeLIS.BelowHalf.Guard (stopS meterS)
open RangeLIS.BelowHalf.Odds (wordsS)
open RangeLIS.SqrtIndel (digitsS)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.Whole (toEv)
open RangeLIS.PaperText.Below.TextFile (FileT)
open RangeLIS.Curve.Ind

/-! ### Small programs -/

/-- **The random integers of B3**: `16 (3B+20) L⁵` words of `L` bits, `L = bits n`. -/
def drawT (B n : ℕ) (w : List Bool) : Steps (List ℕ) := do
  tick
  let b ← digitsS (64 * n + 127)
  wordsS b (16 * (3 * B + 20) * b ^ 5) w

/-- The number of fair bits that are used. -/
def tapeBits (B n : ℕ) : ℕ := Sample.draws B n * bits n

/-- The points in the first `k` slots, in front of `acc`; slots and positions count from 1. -/
def pointsT (M : Array (Option ℕ)) : ℕ → List PaperText.Below.Pt → Steps (List PaperText.Below.Pt)
  | 0, acc => do tick; return acc
  | k + 1, acc => do
    tick
    match M.getD k none with
    | none => pointsT M k acc
    | some p => pointsT M k (((k : ℤ) + 1, (p : ℤ) + 1) :: acc)

/-- Nobody lends anything to the root: the same as in `rootScript`. -/
def noLent : Lent := ⟨1, 0, fun _ => return 0, fun _ _ _ => return 0, fun _ _ _ => return 0⟩

/-! ### The frame -/

/-- The numbers of the frame: events of an epoch, budget of an assignment, limit of an epoch, limit of a query. -/
structure Caps where
  E : ℕ
  U : ℕ
  V : ℕ
  Q : ℕ

/-- **The state besides the file.**  `sd`: size of the grid and random integers; `mirror`: the slots; `date`: how many events there were, `age`: how many in this epoch; `used`: the steps of this epoch, its build included; `credit`: what is left of the budget; `live`: the group, or nothing after a limit was reached. -/
structure Frame (A : Maker) where
  sd : Seed
  cap : Caps
  mirror : Array (Option ℕ)
  date : ℕ
  age : ℕ
  used : ℕ
  credit : ℕ
  live : Option A.State

variable {A : Maker}

/-- Without a group: the mirror only. -/
def Frame.off (F : Frame A) (M : Array (Option ℕ)) : Frame A := ⟨F.sd, F.cap, M, F.date + 1, 0, 0, 0, none⟩

/-- **A new group** at the date `D`: the slab `(0, X]`, the labels `0 … n`, the points of the mirror. -/
def openT (A : Maker) (sd : Seed) (M : Array (Option ℕ)) (D : ℕ) : Steps A.State := do
  let Z ← pointsT M M.size []
  A.birth sd ⟨false, 0, sd.X, 0, sd.n, D⟩ Z

/-- **Preprocessing** for the slots `own` of an array with `n` cells. -/
def startT (A : Maker) (B : ℕ) (cap : Caps) (w : List Bool) (n : ℕ) (own : Array (Option ℕ)) : Steps (Frame A) := do
  tick
  let ws ← drawT B n w
  let χ ← toArrayL ws
  let l ← cellsS own own.size []
  let M ← toArrayL l
  let sd : Seed := ⟨own.size, n, χ⟩
  let r ← meterS cap.V (openT A sd M 0)
  match r with
  | none => return ⟨sd, cap, M, 0, 0, 0, 0, none⟩
  | some (s, u) => return ⟨sd, cap, M, 0, 0, u, cap.V - u, some s⟩

/-- **One event of the file.** -/
def pushT (F : Frame A) (z : Phase) : Steps (Frame A) := do
  tick
  let M ← mirS F.mirror z
  match F.live with
  | none => return F.off M
  | some s =>
    let r ← meterS (min F.credit (F.cap.V - F.used)) (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z))))
    match r with
    | none => return F.off M
    | some (s', u) =>
      if F.age + 1 < F.cap.E then return ⟨F.sd, F.cap, M, F.date + 1, F.age + 1, F.used + u, F.credit - u, some s'⟩
      else
        let r' ← meterS (min (F.credit - u) F.cap.V) (openT A F.sd M (F.date + 1))
        match r' with
        | none => return F.off M
        | some (s'', u') => return ⟨F.sd, F.cap, M, F.date + 1, 0, u', F.credit - u - u', some s''⟩

/-- All events of an assignment, in order. -/
def pushesT : Frame A → List Phase → Steps (Frame A)
  | F, [] => do tick; return F
  | F, z :: zs => do
    tick
    let F' ← pushT F z
    pushesT F' zs

/-- The budget of one more assignment. -/
def Frame.pay (F : Frame A) : Frame A := { F with credit := F.credit + F.cap.U }

/-- **One query**: the pair `(x, j)` at the door of the group. -/
def readT (F : Frame A) (x j : ℤ) : Steps ℕ := do
  tick
  match F.live with
  | none => return 0
  | some s =>
    let r ← stopS F.cap.Q (Rates.askT (A.door s F.date) x j)
    match r with
    | none => return 0
    | some v => return v.toNat

/-- **The structure for arrays**, for any program `A` of a group. -/
def curveService (A : Maker) (B : ℕ) (cap : Caps) : Service (List Bool) where
  State := FileT × Frame A
  start w L := do
    let F ← PaperText.Below.TextFile.buildT L
    let s ← startT A B cap w F.keys.size F.own
    return (F, s)
  assign σ p v := do
    let R ← PaperText.Below.TextFile.assignT σ.1 p v
    let s ← pushesT σ.2.pay R.2
    return (R.1, s)
  ask σ l r := do
    tick
    if r < l then return 0 else readT σ.2 l ((r : ℤ) + 1)

/-- The words of the state: the file, the mirror, the random integers, and at most one word for each step of the present epoch, its build included.  What an epoch has made is thrown away with it. -/
def stateWords (σ : FileT × Frame A) : ℕ := σ.1.cells + σ.2.mirror.size + σ.2.sd.χ.size + σ.2.used

/-! ### The instance -/

/-- A program that is never run: the groups below the last large step have no large crossing (`tower`). -/
def noMaker : Maker where
  State := Unit
  Cap := Unit
  birth _ _ _ := return ()
  act _ _ _ _ := return ()
  test _ _ _ _ := return []
  desk _ _ _ _ := ⟨fun _ => return [], fun _ => return [], fun _ _ => return 0, calmScreen⟩
  capture _ _ := return ()
  block _ := ⟨0, fun _ => ⟨0, 0, 0, 0, return ⟨(⟨0, 0, 0, .cold⟩, .nil), none⟩, fun s _ => return s, fun _ _ => return none⟩, fun _ => return [], fun _ => return []⟩
  door _ _ := ⟨fun _ _ => return (⟨0, ⟨0, 0, 0, 0⟩⟩, .direct), fun _ _ _ => return 0, fun _ _ => return [], fun _ => return [], fun _ _ _ _ => return none, fun _ _ _ _ => return [], fun _ _ _ => return [], fun _ _ _ => return []⟩

/-- The numbers of the frame for assignments `n^a`: the epoch of the plan with the factor `M = c lg^k n`, and the limits `C n^a`, `C n^(1+ε)`, `C n^(curve a + ε)`. -/
noncomputable def capsOf (P : Rates.Plan) (c k : ℕ) (C a ε : ℝ) (n : ℕ) : Caps :=
  ⟨P.E (c * DynLIS.CubeOuter.lg n ^ k) n, ⌈C * (n : ℝ) ^ a⌉₊, ⌈C * (n : ℝ) ^ (1 + ε)⌉₊, ⌈C * (n : ℝ) ^ (Rates.curve a + ε)⌉₊⟩

end RangeLIS.Curve.Top
