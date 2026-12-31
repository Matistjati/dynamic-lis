module

public import RangeLIS.CubeOuter.CalmTable

/-!
# A block: build, probe, and a change of the profile that enters: the programs

A block is a table of rooms; a room has the parts of one window: the short window if its scale is the smallest one, and one layer of pivots for each
repetition. The programs take the operations of the parts as arguments: the cutter, a layer (`PartOps`, and `pivot`, which reads the point of a pivot
by its number: `PivotReads`), a short window, and the table.

* `probe j`: the threshold `j` itself, and all parts of the rooms at the column `j`; the greatest value, over all parts that reach it the least `lo`,
  the greatest `hi`, and some pivot (`better`).
* `shift`: only the rooms at the two ends of the interval change. The rooms at the second end that contain the first end too are left out, because
  they are done already.
* `search`: in the state with the larger profile; the first key where the least winner is at or after the start of the interval, and the first key
  where the greatest winner is past its end.
* `external`: whether the profile rises or falls is seen at the start of the interval: the larger profile is the new one iff they agree there. If it
  rises, first `shift`, then `search`; otherwise the other way round. An empty interval changes nothing, and an empty interval is never reported.

Values and steps: `CalmBest.lean`, `CalmProbe.lean`, `CalmShift.lean`, `CalmSearch.lean`, `CalmBuild.lean`. The theorem: `CalmGood.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

/-- What a block is made of. -/
structure Kit (β π τ : Type) (M R : ℕ) where
  cut : Cutter M R
  long : PartOps π (Array (Option Jump)) (Option (Found × ℕ × ℤ))
  pivot : π → ℕ → Run Point
  short : PartOps τ (List Band) Found
  table : TableOps β π τ

namespace O5

variable {β π τ : Type} {M R : ℕ}

/-! ### Probe -/

/-- The better one of two answers; if they are equally good, both count. -/
def better (x y : Found × Option Tip) : Found × Option Tip :=
  if x.1.value < y.1.value then y
  else if y.1.value < x.1.value then x
  else (⟨x.1.value, min x.1.lo y.1.lo, max x.1.hi y.1.hi⟩, match y.2 with
    | none => x.2
    | some u => some u)

/-- The layers of one window, from number `q` on. -/
def askLayers (K : Kit β π τ M R) (d : ℤ → Steps ℤ) (j : ℤ) (w : Win) : List π → ℕ → Found × Option Tip → Steps (Found × Option Tip)
  | [], _, b => do tick; return b
  | s :: ss, q, b => do
    tick
    let o ← K.long.probe d s j
    match o with
    | none => askLayers K d j w ss (q + 1) b
    | some (f, t, W) =>
      let p ← K.pivot s t
      askLayers K d j w ss (q + 1) (better b (f, some ⟨w, q, t, p, W⟩))

def askShort (K : Kit β π τ M R) (d : ℤ → Steps ℤ) (j : ℤ) (r : Room π τ) (b : Found × Option Tip) : Steps (Found × Option Tip) := do
  tick
  if r.win.k = 0 then
    match r.short with
    | none => return b
    | some s =>
      let f ← K.short.probe d s j
      return better b (f, none)
  else return b

def askRooms (K : Kit β π τ M R) (d : ℤ → Steps ℤ) (j : ℤ) : List (Room π τ) → Found × Option Tip → Steps (Found × Option Tip)
  | [], b => do tick; return b
  | r :: rs, b => do
    tick
    let x ← askShort K d j r b
    let y ← askLayers K d j r.win r.layers 0 x
    askRooms K d j rs y

def probe (K : Kit β π τ M R) (s : β) (d : ℤ → Steps ℤ) (j : ℤ) : Steps (Found × Option Tip) := do
  let x ← d j
  let rs ← K.table.near s j
  askRooms K d j rs (⟨x, j, j⟩, none)

/-! ### A change of the profile that enters -/

def shiftRoom (K : Kit β π τ M R) (dhi dnew : ℤ → Steps ℤ) (I : Jump) (r : Room π τ) : Steps (Room π τ) := do
  let ls ← traverseL (K.long.shift dhi dnew I) r.layers
  if r.win.k = 0 then
    match r.short with
    | none => return ⟨r.win, none, ls⟩
    | some s =>
      let s' ← K.short.shift dhi dnew I s
      return ⟨r.win, some s', ls⟩
  else return ⟨r.win, r.short, ls⟩

/-- Is the column one of the window? -/
def meetsO (w : Win) (o : Option ℤ) : Bool :=
  match o with
  | none => false
  | some j => meets w j

/-- Replace the rooms of the list in the table, except those that contain the column `skip`. -/
def shiftRooms (K : Kit β π τ M R) (dhi dnew : ℤ → Steps ℤ) (I : Jump) (skip : Option ℤ) : List (Room π τ) → β → Steps β
  | [], s => do tick; return s
  | r :: rs, s => do
    tick
    if meetsO r.win skip then shiftRooms K dhi dnew I skip rs s
    else
      let r' ← shiftRoom K dhi dnew I r
      let s' ← K.table.put s r'
      shiftRooms K dhi dnew I skip rs s'

def shift (K : Kit β π τ M R) (s : β) (dhi dnew : ℤ → Steps ℤ) (I : Jump) : Steps β := do
  let rs ← K.table.near s I.first
  let s₁ ← shiftRooms K dhi dnew I none rs s
  match I.stop with
  | none => return s₁
  | some b =>
    let rs' ← K.table.near s b
    shiftRooms K dhi dnew I (some I.first) rs' s₁

/-- Where the profile that leaves differs; `s` is right for the larger profile, which `d` reads. -/
def search (K : Kit β π τ M R) (s : β) (find : Finder) (d : ℤ → Steps ℤ) (I : Jump) : Steps (Option Jump) := do
  let a ← find fun j => do
    let x ← probe K s d j
    return decide (I.first ≤ x.1.lo)
  match a, I.stop with
  | none, _ => return none
  | some a, none => return some ⟨a, none⟩
  | some a, some b =>
    let e ← find fun j => do
      let x ← probe K s d j
      return decide (b ≤ x.1.hi)
    match e with
    | none => return some ⟨a, none⟩
    | some e => if a < e then return some ⟨a, some e⟩ else return none

/-- The interval is not empty. -/
def isFull (I : Jump) : Bool :=
  match I.stop with
  | none => true
  | some b => decide (I.first < b)

def external (K : Kit β π τ M R) (s : β) (find : Finder) (dhi dnew : ℤ → Steps ℤ) (I : Jump) : Steps (β × Option Jump) := do
  tick
  if isFull I then
    let x ← dhi I.first
    let y ← dnew I.first
    if x = y then
      let s' ← shift K s dhi dnew I
      let o ← search K s' find dhi I
      return (s', o)
    else
      let o ← search K s find dhi I
      let s' ← shift K s dhi dnew I
      return (s', o)
  else return (s, none)

/-! ### Build -/

def mkRoom (K : Kit β π τ M R) (d : ℤ → Steps ℤ) (x : WinData) : Steps (Room π τ) := do
  let ls ← traverseL (fun ps => K.long.build d x.win x.pts x.vals ps) x.layers
  if x.win.k = 0 then
    let s ← K.short.build d x.win x.pts x.vals []
    return ⟨x.win, some s, ls⟩
  else return ⟨x.win, none, ls⟩

def build (K : Kit β π τ M R) (T c : ℕ) (ω : Tape (Shared.Scale M) R) (d : ℤ → Steps ℤ) (S : List Point) : Steps β := do
  let xs ← K.cut T c ω S
  let rs ← traverseL (mkRoom K d) xs
  K.table.build rs

end O5

/-- The operations of a block; the local event is made by `Event*.lean`. -/
def blockOps {β π τ : Type} {M R : ℕ} (K : Kit β π τ M R) (T c : ℕ)
    (event : β → Finder → (ℤ → Run ℤ) → Point → Bool → Run (β × Option Jump)) : BlockOps β M R :=
  ⟨O5.build K T c, O5.probe K, O5.external K, event⟩

end DynLIS.CubeOuter
