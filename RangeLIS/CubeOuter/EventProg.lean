module

public import RangeLIS.CubeOuter.EventDefs

/-!
# A point of the strip appears or disappears: the program (definitions only)

`eventS` changes one block. Let `y` be the value of the point.

1. *Admit.* In every window that holds `y` (at most two of each scale) the value `y` gets a row, so that the two states have the same rows.
2. *Event.* The parts of these windows (a short window, one layer for each repetition) are changed. Each gives its state before and after, and a
   report: bands for a short window, the columns where the second half of a pivot grew for a layer. This makes two blocks, one without and one with
   the point; both can be probed.
3. *Search and finish* (`EventDefs.lean`).

`Kit` are the operations of the other parts. Its `fuel` is a number that bounds the steps of the walk: the pivots of the block, two short windows,
and one (`fuelOf`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps

/-- The operations of the other parts. -/
structure Kit (β π τ : Type) (M R : ℕ) where
  calm : BlockOps β M R
  table : TableOps β π τ
  long : PartOps π (Array (Option Jump)) (Option (Found × ℕ × ℤ))
  half : π → ℕ → ℤ → Run ℤ
  short : PartOps τ (List Band) Found
  fuel : ℕ

/-- What the parts of one window reported. -/
structure Report where
  win : Win
  bands : List Band
  gains : List (Array (Option Jump))

variable {β π τ : Type} {M R : ℕ} (K : Kit β π τ M R)

/-- The value `y` gets a row in every part of the window. -/
def admitS (d : ℤ → Run ℤ) (y : ℤ) (ρ : Room π τ) : Run (Room π τ) := do
  tick
  let ls ← traverseL (K.long.admit d y) ρ.layers
  match ρ.short with
  | none => return ⟨ρ.win, none, ls⟩
  | some s =>
    if ρ.win.k = 0 then
      let s' ← K.short.admit d y s
      return ⟨ρ.win, some s', ls⟩
    else return ⟨ρ.win, none, ls⟩

/-- Change every part of the window: before, after, report. -/
def changeS (d : ℤ → Run ℤ) (z : Point) (add : Bool) (ρ : Room π τ) : Run (Room π τ × Room π τ × Report) := do
  tick
  let es ← traverseL (K.long.event d z add) ρ.layers
  let l₀ ← mapL (fun e => e.1) es
  let l₁ ← mapL (fun e => e.2.1) es
  let gs ← mapL (fun e => e.2.2) es
  match ρ.short with
  | none => return (⟨ρ.win, none, l₀⟩, ⟨ρ.win, none, l₁⟩, ⟨ρ.win, [], gs⟩)
  | some s =>
    if ρ.win.k = 0 then
      let e ← K.short.event d z add s
      return (⟨ρ.win, some e.1, l₀⟩, ⟨ρ.win, some e.2.1, l₁⟩, ⟨ρ.win, e.2.2, gs⟩)
    else return (⟨ρ.win, none, l₀⟩, ⟨ρ.win, none, l₁⟩, ⟨ρ.win, [], gs⟩)

/-- Put some rooms into the table. -/
def putsS (s : β) : List (Room π τ) → Run β
  | [] => do tick; return s
  | ρ :: l => do
    tick
    let s' ← K.table.put s ρ
    putsS s' l

/-! ### Reading one pivot -/

def roomS (w : Win) : List (Room π τ) → Run (Option (Room π τ))
  | [] => do tick; return none
  | ρ :: l => do
    tick
    if sameWin ρ.win w then return some ρ else roomS w l

def reportS (w : Win) : List Report → Run (Option Report)
  | [] => do tick; return none
  | ρ :: l => do
    tick
    if sameWin ρ.win w then return some ρ else reportS w l

def nthS {α : Type} : List α → ℕ → Run (Option α)
  | [], _ => do tick; return none
  | x :: _, 0 => do tick; return some x
  | _ :: l, k + 1 => do
    tick
    nthS l k

/-- The second half of the pivot of a tip, up to the column `j`. -/
def halfS (s : β) (u : Tip) (j : ℤ) : Run ℤ := do
  tick
  let rs ← K.table.near s j
  let o ← roomS u.win rs
  match o with
  | none => return 0
  | some ρ =>
    let x ← nthS ρ.layers u.q
    match x with
    | none => return 0
    | some x => K.half x u.t j

/-- The columns where it grew. -/
def gainS (reps : List Report) (u : Tip) : Run (Option Jump) := do
  tick
  let o ← reportS u.win reps
  match o with
  | none => return none
  | some ρ =>
    let x ← nthS ρ.gains u.q
    match x with
    | none => return none
    | some gs => return gs.getD u.t none

/-! ### The event -/

/-- Steps 1 and 2: the block before and after, both with a row for the value of the point, and the reports. -/
def bothS (s : β) (d : ℤ → Run ℤ) (z : Point) (add : Bool) : Run (β × β × List Report) := do
  tick
  let rs ← K.table.near s z.2
  let hs ← filterL (fun ρ : Room π τ => holds ρ.win z.2) rs
  let as ← traverseL (admitS K d z.2) hs
  let es ← traverseL (changeS K d z add) as
  let r₀ ← mapL (fun e => e.1) es
  let r₁ ← mapL (fun e => e.2.1) es
  let reps ← mapL (fun e => e.2.2) es
  let s₀ ← putsS K s r₀
  let s₁ ← putsS K s r₁
  return (s₀, s₁, reps)

/-- What the search sees, if `lo` and `up` are the blocks without and with the point. -/
def lookOf (find : Finder) (d : ℤ → Run ℤ) (lo up : β) (reps : List Report) (shorts : List (Win × List Band)) : Look :=
  ⟨find, K.calm.probe lo d, K.calm.probe up d, halfS K lo, gainS reps, shorts⟩

def eventS (s : β) (find : Finder) (d : ℤ → Run ℤ) (z : Point) (add : Bool) : Run (β × Option Jump) := do
  let b ← bothS K s d z add
  let zs ← filterL (fun ρ : Report => decide (ρ.win.k = 0)) b.2.2
  let shorts ← mapL (fun ρ : Report => (ρ.win, ρ.bands)) zs
  let E := lookOf K find d (if add then b.1 else b.2.1) (if add then b.2.1 else b.1) b.2.2 shorts
  let o ← searchS E K.fuel z.2
  let I ← finishS E o
  return (b.2.1, I)

/-- The block with its local event; build, probe and external event are those of part 5. -/
def eventOps : BlockOps β M R := { K.calm with event := eventS K }

/-- A bound for the steps of the walk: the pivots of the block, two short windows, and one. -/
def fuelOf (T M R c : ℕ) : ℕ := R * (c * (2 * M * (Nat.log 2 M + 1)) / T) + 3

end DynLIS.CubeOuter.O6
