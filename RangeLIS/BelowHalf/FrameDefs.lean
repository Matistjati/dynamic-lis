module

public import RangeLIS.BelowHalf.FileService
public import RangeLIS.BelowHalf.Guard
public import RangeLIS.BelowHalf.OddsTape
public import RangeLIS.BelowHalf.PartDefs
public import RangeLIS.BelowHalf.ScaleNat

/-!
# Range LIS with both operations below `√n`: the frame around the terms (programs only)

From the operations of the three kinds of terms (`TermOps`: a leaf, a low and a high rectangle of the outer partition, 8) to an `Index` for the grid, so with
`FileService.lean` to a service for range LIS. The contract of the terms is in `FrameSpec.lean`. Three layers:

* **an epoch** (`EpochOps`, `epochOps`): the outer partition of the points at one date, and one state for each term in an array. A phase goes to every term that sees its
  point, a query to the one term of its pair.
* **the frame** (`Frame`, `pushF`, `askF`): the mirror, the age of the epoch, and the guard. Each phase first deposits `U` steps. The work of the phase, and after `E`
  phases that of the next epoch, runs with the credit as its limit (`Guard.meterS`), and its steps are debited. A new epoch starts with credit 0. A query runs with the limit
  `Q`. If a limit is reached in a phase or in preprocessing, the epoch is given up for good (`live = none`): all later answers are 0, and the mirror goes on.
* **preprocessing** (`startF`): the words, the side `R`, the limits `K (lg n) ^ e · T` and `K (lg n) ^ e · N`, a copy of the slots (the file writes into its own), and the first epoch.

`Env` has the parameters as fields, so that tests can use small ones. `startF` puts in those of the proof on paper (`Env.std`): 256 bins, `S = W`, `P = T ^ 2`, and `E`.

The type of the state is a field of the operations, as in `Index`, so that `Checks/Charges.lean` can check that it is data.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open PivotAlg (lg)
open SqrtIndel (digitsS)
open Odds (drawS)
open Scale (sideS)
open Guard (stopS meterS)

/-! ### Parameters -/

/-- What every operation is told: cells `n`, side `R`, last column `X`, the random words, and the outer partition: bins `B`, scale `S`, cutoff `P`; `E` phases in an epoch. -/
structure Env where
  n : ℕ
  R : ℕ
  X : ℕ
  ws : List ℕ
  B : ℕ
  S : ℕ
  P : ℕ
  E : ℕ

/-- The parameters of the proof on paper. `startF` computes them (`start_val`). -/
def Env.std (n R X : ℕ) (ws : List ℕ) : Env := ⟨n, R, X, ws, 256, W⟮R⟯, T⟮R⟯ ^ 2, E⟮R⟯⟩

/-! ### Terms -/

/-- **A structure for one term** of the outer partition. `build` gets the term with the points of its span; `edit` a point that comes (`true`) or goes; `ask` a pair of heights. -/
structure TermOps where
  State : Type
  build : Env → Entry → Steps State
  edit : Env → State → Point → Bool → Steps State
  ask : Env → State → ℤ → ℤ → Steps ℤ

/-- One of three. -/
inductive Tri (α β γ : Type) where
  | leaf (x : α)
  | low (x : β)
  | high (x : γ)

/-- The three kinds together. -/
def joinT (A B C : TermOps) : TermOps where
  State := Tri A.State B.State C.State
  build env e := match e.term.kind with
    | .leaf => do let x ← A.build env e; return .leaf x
    | .low => do let x ← B.build env e; return .low x
    | .high => do let x ← C.build env e; return .high x
  edit env s z up := match s with
    | .leaf x => do let y ← A.edit env x z up; return .leaf y
    | .low x => do let y ← B.edit env x z up; return .low y
    | .high x => do let y ← C.edit env x z up; return .high y
  ask env s i j := match s with
    | .leaf x => A.ask env x i j
    | .low x => B.ask env x i j
    | .high x => C.ask env x i j

/-! ### An epoch -/

/-- A structure that is built from the points at one date and lives for `E` phases. -/
structure EpochOps where
  State : Type
  opn : Env → List Point → Steps State
  push : Env → State → Point → Bool → Steps State
  ask : Env → State → ℤ → ℤ → Steps ℤ

/-- The partition, and the states of the terms by number. -/
structure Epoch (σ : Type) where
  part : Part
  terms : Array (Option σ)

/-- All terms of a partition in front of `acc`, by number. -/
def listS : Part → List Entry → Steps (List Entry)
  | .leaf e, acc => do tick; return e :: acc
  | .node _ es L R, acc => do
    tick
    let a ← listS R acc
    let b ← listS L a
    appendL es b

/-- A phase at the terms of a list. -/
def editAll (O : TermOps) (env : Env) (z : Point) (up : Bool) : List Entry → Array (Option O.State) → Steps (Array (Option O.State))
  | [], a => do tick; return a
  | e :: es, a => do
    tick
    match a.getD e.id none with
    | none => editAll O env z up es a
    | some s =>
      let s' ← O.edit env s z up
      let a' ← writeA a e.id (some s')
      editAll O env z up es a'

/-- **An epoch from the terms.** -/
def epochOps (O : TermOps) : EpochOps where
  State := Epoch O.State
  opn env Z := do
    tick
    let r ← partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z
    let es ← listS r.1 []
    let ss ← traverseL (fun e => do let s ← O.build env e; return some s) es
    let a ← toArrayL ss
    return ⟨r.1, a⟩
  push env G z up := do
    tick
    let es ← incidentS z.2 G.part
    let a ← editAll O env z up es G.terms
    return ⟨G.part, a⟩
  ask env G i j := do
    tick
    let r ← findS i j G.part
    match r with
    | none => return 0
    | some e => match G.terms.getD e.id none with
      | none => return 0
      | some s => O.ask env s i j

/-! ### The frame -/

/-- `U`: the deposit of a phase. `Q`: the limit of a query. `credit`: what the phases of this epoch have deposited and not used. -/
structure Frame (ε : Type) where
  env : Env
  U : ℕ
  Q : ℕ
  mirror : Array (Option ℕ)
  age : ℕ
  credit : ℕ
  live : Option ε

variable {ε : Type}

/-- The next epoch, from the mirror alone. -/
def renewS (O : EpochOps) (env : Env) (M : Array (Option ℕ)) : Steps O.State := do
  let Z ← pointsS M M.size []
  O.opn env Z

/-- Without an epoch: the mirror only. -/
def Frame.off (F : Frame ε) (M : Array (Option ℕ)) : Frame ε := ⟨F.env, F.U, F.Q, M, 0, 0, none⟩

/-- **One phase.** -/
def pushF (O : EpochOps) (F : Frame O.State) (z : Phase) : Steps (Frame O.State) := do
  tick
  let M ← mirS F.mirror z
  match F.live with
  | none => return F.off M
  | some e =>
    let r ← meterS (F.credit + F.U) (O.push F.env e z.head z.fill)
    match r with
    | none => return F.off M
    | some (e', u) =>
      if F.age + 1 < F.env.E then return ⟨F.env, F.U, F.Q, M, F.age + 1, F.credit + F.U - u, some e'⟩
      else
        let r' ← stopS (F.credit + F.U - u) (renewS O F.env M)
        return ⟨F.env, F.U, F.Q, M, 0, 0, r'⟩

/-- **One query.** -/
def askF (O : EpochOps) (F : Frame O.State) (i j : ℕ) : Steps ℕ := do
  tick
  match F.live with
  | none => return 0
  | some e =>
    let r ← stopS F.Q (O.ask F.env e i j)
    match r with
    | none => return 0
    | some v => return v.toNat

/-- `b ^ e`. -/
def powS (b : ℕ) : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | e + 1 => do
    tick
    let p ← powS b e
    return b * p

/-- The first `k` cells of an array, in front of `acc`. -/
def cellsS (M : Array (Option ℕ)) : ℕ → List (Option ℕ) → Steps (List (Option ℕ))
  | 0, acc => do tick; return acc
  | k + 1, acc => do
    tick
    cellsS M k (M.getD k none :: acc)

/-- **Preprocessing.** `K` and `e` give the limits, `a` and `c` the number of words. -/
def startF (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) : Steps (Frame O.State) := do
  tick
  let ws ← drawS a c n bits
  let L ← digitsS (n + 2)
  let R ← sideS L n
  let p ← powS L e
  let l ← cellsS own own.size []
  let M ← toArrayL l
  let t ← powS R eT
  let w ← powS R eW
  let d ← powS R eE
  let env : Env := ⟨n, R, 2 * own.size, ws, 256, w, t * t, d⟩
  let r ← stopS (K * p * (t * d)) (renewS O env M)
  return ⟨env, K * p * t, K * p * t, M, 0, 0, r⟩

/-- **The index for the grid.** -/
def index (O : EpochOps) (K e a c : ℕ) : Index (List Bool) where
  State := Frame O.State
  build := startF O K e a c
  push := pushF O
  ask := askF O

end RangeLIS.BelowHalf.Frame
