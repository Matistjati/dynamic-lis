import RangeLIS.Curve.CTools

/-!
# The composition: the state of a group and its commands

**Paper:** `thm:levels`.

`compose T B` (CStep.lean) is one explicit `Step`.  This file has the state and the commands `birth`, `event`, `expose`, `open_`.

| text | here |
|---|---|
| "At birth … first build independent geometry and static profiles" | `birthT`: no family is there; `bearT` for one region |
| "In a subsequent event update physical children before their parent.  Complete due adoptions on the old incoming inputs … Complete due openings from already updated child geometries" | `genEventT`: inside `HighTool.event`, `LowTool.event` |
| "On a vertical renewal within a parent period attach the replacement using that period's frozen family" | `eventT`, last lines: `closesT`, `bornT`, then the searches: `move` for the generations that stay, `startT` for the new ones with the family that is lent now, real or artificial |
| "then expose its new family" | `exposeT`, `openT`: commands of their own, after the event |

**Names.**  A generation is number `g.name` of `gens`, a term is number `C.name` of `cells`; the terms of a small triangle have consecutive numbers.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Store (Table)
open WaveLIS (Point)

/-! ### Small programs -/

/-- One more cell of an array. -/
def pushT {α : Type} (a : Array α) (x : α) : Steps (Array α) := do tick; return a.push x

/-- The least `k` with `m ≤ 2 ^ k`, from `p = 2 ^ k` on. -/
def clogT (m : ℕ) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, k, _ => do tick; return k
  | f + 1, k, p => do
    tick
    if m ≤ p then return k else clogT m f (k + 1) (2 * p)

/-- The entry with the date `d` in an array that is ordered by dates; `lo … hi - 1` are left. -/
def seekT {β : Type} (a : Array (ℕ × β)) (d : ℕ) : ℕ → ℕ → ℕ → Steps (Option β)
  | 0, _, _ => do tick; return none
  | f + 1, lo, hi => do
    tick
    if hi ≤ lo then return none
    let m := (lo + hi) / 2
    match a[m]? with
    | none => return none
    | some x => if x.1 = d then return some x.2 else if x.1 < d then seekT a d f (m + 1) hi else seekT a d f lo m

/-! ### The state -/

/-- One term: high (of a small triangle, or of a large crossing), or another one (ordinary in a small triangle, or the low cell). -/
abbrev Cell (T : Tools) (A A' : Maker) : Type := (T.small.High ⊕ (T.high A).St) ⊕ (T.small.Flat ⊕ (T.low A').St)

/-- What never changes in a generation: `P`, `D`: its region and the date at its birth, which no program reads again (for statements); its terms have the names `o, …, o + m - 1`. -/
structure Base where
  g : Gen
  P : Plan
  D : ℕ
  o : ℕ
  m : ℕ

/-- One generation: `tri`, if it is a small triangle; `names`: its searches. -/
structure GenRec (T : Tools) where
  b : Base
  tri : Option T.small.St
  names : Option T.name.St

/-- **The state of a group.**  `clock`: the number of its events.  `fam`: the present family, `true` for real names, with the date at which its period began.  `opens`: the openings with their dates. -/
structure GroupSt (T : Tools) (A A' : Maker) where
  fx : Fix
  clock : ℕ
  logs : T.log.St
  gens : Array (GenRec T)
  cells : Array (Cell T A A')
  fam : Option (Bool × ℕ)
  opens : Array (ℕ × Took × Low.Versions Low.Ver)

variable {T : Tools} {A A' : Maker}

def smallCell (x : T.small.High ⊕ T.small.Flat) : Cell T A A' := Sum.elim (fun x => .inl (.inl x)) (fun x => .inr (.inl x)) x

/-! ### New generations -/

/-- New terms with the next numbers. -/
def addCellsT : List (Box × Cell T A A') → Array (Cell T A A') → Steps (List Term × Array (Cell T A A'))
  | [], C => do tick; return ([], C)
  | x :: L, C => do
    tick
    let o := C.size
    let C' ← pushT C x.2
    let r ← addCellsT L C'
    return (⟨o, x.1⟩ :: r.1, r.2)

/-- One term of a large crossing at its birth. -/
def largeCellT (P : Plan) (D : ℕ) (fx : Fix) (c : Box × Bool × List Point) : Steps (Box × Cell T A A') := do
  let q : Plot := ⟨fx, c.1, P.p, D, c.2.2⟩
  if c.2.1 then
    let x ← (T.high A).birth q
    return (c.1, .inl (.inr x))
  else
    let x ← (T.low A').birth q
    return (c.1, .inr (.inr x))

/-- **A new generation** on the region `P` at the date `D`, without searches. -/
def bearT (P : Plan) (D : ℕ) (s : GroupSt T A A') : Steps (Gen × GroupSt T A A') := do
  let q : Plot := ⟨s.fx, P.dom, P.p, D, P.pts⟩
  if P.dom.Small then
    let r ← T.small.build q
    let l ← mapL (fun x => (x.1, smallCell x.2)) r.2
    let o := s.cells.size
    let u ← addCellsT l s.cells
    let g : Gen := ⟨s.gens.size, P.dom, s.clock, u.1⟩
    let G ← pushT s.gens ⟨⟨g, P, D, o, u.2.size - o⟩, some r.1, none⟩
    return (g, { s with gens := G, cells := u.2 })
  else
    let c ← T.cut q
    let l ← traverseL (largeCellT P D s.fx) c
    let o := s.cells.size
    let u ← addCellsT l s.cells
    let g : Gen := ⟨s.gens.size, P.dom, s.clock, u.1⟩
    let G ← pushT s.gens ⟨⟨g, P, D, o, u.2.size - o⟩, none, none⟩
    return (g, { s with gens := G, cells := u.2 })

def bornT (D : ℕ) : List Plan → GroupSt T A A' → Steps (List Gen × GroupSt T A A')
  | [], s => do tick; return ([], s)
  | P :: L, s => do
    tick
    let r ← bearT P D s
    let u ← bornT D L r.2
    return (r.1 :: u.1, u.2)

/-- **The birth of a group** (D6, the initial price of (33)). -/
def birthT (N : Num) (sd : Seed) (I : Place) (Z : List Point) : Steps (GroupSt T A A') := do
  let m := PaperText.Below.NN sd.n
  let b ← clogT m m 0 1
  let fx : Fix := ⟨N, sd, b, I⟩
  let r ← T.log.birth fx Z
  let u ← bornT I.D₀ r.2 ⟨fx, 0, r.1, #[], #[], none, #[]⟩
  let logs ← T.log.put u.1 u.2.logs
  return { u.2 with logs := logs }

/-! ### One event -/

/-- The changed terms of a small triangle back to their places; its terms have the numbers `o … o + m - 1`. -/
def storeT (o m : ℕ) : List (ℕ × (T.small.High ⊕ T.small.Flat)) → Array (Cell T A A') → Steps (Array (Cell T A A'))
  | [], C => do tick; return C
  | x :: L, C => do
    tick
    if x.1 < m then
      let C' ← writeA C (o + x.1) (smallCell x.2)
      storeT o m L C'
    else storeT o m L C

/-- A program for the large cells of a list of terms. -/
def cellsT (fh : (T.high A).St → Steps (T.high A).St) (fl : (T.low A').St → Steps (T.low A').St) : List Term → Array (Cell T A A') → Steps (Array (Cell T A A'))
  | [], C => do tick; return C
  | t :: L, C => do
    tick
    match C[t.name]? with
    | some (.inl (.inr x)) => do
      let y ← fh x
      let C' ← writeA C t.name (.inl (.inr y))
      cellsT fh fl L C'
    | some (.inr (.inr x)) => do
      let y ← fl x
      let C' ← writeA C t.name (.inr (.inr y))
      cellsT fh fl L C'
    | _ => cellsT fh fl L C

/-- **The event `v` at a generation that sees it.** -/
def genEventT (D : ℕ) (v : Ev) (g : Gen) (s : GroupSt T A A') : Steps (GroupSt T A A') := do
  match s.gens[g.name]? with
  | some ⟨b, some t, n⟩ => do
    let r ← T.small.event s.fx D v t
    let C ← storeT b.o b.m r.2 s.cells
    let G ← writeA s.gens g.name ⟨b, some r.1, n⟩
    return { s with gens := G, cells := C }
  | _ => do
    let L ← filterL (fun C : Term => decide (C.dom.Sees v.c.2)) g.terms
    let C ← cellsT ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) L s.cells
    return { s with cells := C }

/-- **The retirement of a generation** at the date `D`: T3 and the index of its life. -/
def genCloseT (D : ℕ) (g : Gen) (s : GroupSt T A A') : Steps (GroupSt T A A') := do
  match s.gens[g.name]? with
  | some ⟨b, some t, n⟩ => do
    let r ← T.small.close s.fx D t
    let C ← storeT b.o b.m r.2 s.cells
    let G ← writeA s.gens g.name ⟨b, some r.1, n⟩
    return { s with gens := G, cells := C }
  | _ => do
    let C ← cellsT ((T.high A).close s.fx D) ((T.low A').close s.fx D) g.terms s.cells
    return { s with cells := C }

def eachT {σ α : Type} (f : α → σ → Steps σ) : List α → σ → Steps σ
  | [], s => do tick; return s
  | x :: L, s => do
    tick
    let s' ← f x s
    eachT f L s'

/-- All closings of one date, and what comes after them. -/
def closesT (D : ℕ) : List (Gen × List Plan) → GroupSt T A A' → Steps (List Gen × GroupSt T A A')
  | [], s => do tick; return ([], s)
  | x :: L, s => do
    tick
    let s' ← genCloseT D x.1 s
    let r ← bornT D x.2 s'
    let u ← closesT D L r.2
    let l ← appendL r.1 u.1
    return (l, u.2)

end RangeLIS.Curve.Ind.Comp
