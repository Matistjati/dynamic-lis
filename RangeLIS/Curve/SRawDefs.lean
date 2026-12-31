import RangeLIS.Curve.SProgDefs

/-!
# S4, the tests at one raw factor: the services and the program (definitions only)

**Paper:** `lem:flags`, `lem:term-tests`.

"Find the sublist meeting the cell, and that contained, by two bisections per axis. …  Use the same searches on both date lists.  Each surviving box belongs to at most one listed cell per date in one factor.  For a fixed layer and date, filter out boxes not using it or with absent contacts.  The remaining (6) sublist is still ordered."

**Services** (`RawS`), only for the **listed** terms, those whose scores may differ between the dates:
* an ordinary term (`UsualS`): its square and a `Screen` of the raw difference on it;
* a high cell (`HighS`): `X × Z`, its layers with a `Screen` for each leg, and the runs of the raw difference on the four lines (7).

**Contacts.**  A note is the list `(layer, first contact)` that H returns for the edge of a path (`Ans.con`, `G.Right`).  A layer without an entry has no known contact.

**Program** (`rawT`).  The places go into an array.  Every listed term finds the range of the places that meet it by bisections (`rangeT`), reads this range only, and returns the numbers of the places that fail.  At the end these numbers are marked.  No step looks at a term that is not listed, and no term looks at the whole list.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

/-! ### Services -/

structure UsualS where
  box : Box
  screen : Screen

/-- One layer: its name, the first and the last pivot, and the screens of the two legs. -/
structure LegS (ι : Type) where
  name : ι
  p₀ : ℤ
  p₁ : ℤ
  first : Screen
  last : Screen

/-- A listed high cell.  `edge false s`: the runs along `X` at `j_* = min Z` (`s = false`) or `max Z`; `edge true s`: the runs along `Z` at `x_* = min X` or `max X`. -/
structure HighS (ι : Type) where
  box : Box
  layers : List (LegS ι)
  edge : Bool → Bool → Steps (List Piece)

structure RawS (ι : Type) where
  usual : List UsualS
  high : List (HighS ι)

/-! ### Bisection -/

/-- The first place in `[lo, hi)` where `p` holds, or `hi`; `p` stays true after its first place. -/
def bisT (p : ℕ → Steps Bool) : ℕ → ℕ → ℕ → Steps ℕ
  | 0, lo, _ => do tick; return lo
  | e + 1, lo, hi => do
    tick
    if hi ≤ lo then return lo
    else
      let t ← p ((lo + hi) / 2)
      if t then bisT p e lo ((lo + hi) / 2) else bisT p e ((lo + hi) / 2 + 1) hi

variable {α ι : Type}

/-- A test of one array cell. -/
def readT (A : Array α) (p : α → Bool) (i : ℕ) : Steps Bool := do tick; return (A[i]?).any p

/-- The first place with `p` in the whole array. -/
def firstA (A : Array α) (p : α → Bool) : Steps ℕ := bisT (readT A p) (A.size + 1) 0 A.size

abbrev Notes (ι : Type) := List (ι × ℤ)

/-- "By two bisections per axis": the places whose box at the date `d` meets `z` in both coordinates are `lo ≤ i < hi`. -/
def rangeT (A : Array (Case (Notes ι))) (d : Bool) (z : Box) : Steps (ℕ × ℕ) := do
  let a ← firstA A fun x => decide (z.r₁ ≤ (x.box d).r₂)
  let b ← firstA A fun x => decide (z.c₁ ≤ (x.box d).c₂)
  let u ← firstA A fun x => decide (z.r₂ < (x.box d).r₁)
  let v ← firstA A fun x => decide (z.c₂ < (x.box d).c₁)
  return (max a b, min u v)

/-- `m` places from `i` on, with their numbers. -/
def segT (A : Array α) : ℕ → ℕ → Steps (List (ℕ × α))
  | _, 0 => do tick; return []
  | i, m + 1 => do
    tick
    match A[i]? with
    | none => return []
    | some x =>
      let R ← segT A (i + 1) m
      return (i, x) :: R

/-- The box is contained in `z`, in both coordinates. -/
def within (b z : Box) : Bool := decide ((z.r₁ ≤ b.r₁ ∧ b.r₂ ≤ z.r₂) ∧ z.c₁ ≤ b.c₁ ∧ b.c₂ ≤ z.c₂)

/-- The numbers of the places without a constant. -/
def missT : List (ℕ × α) → List (Option ℤ) → Steps (List ℕ)
  | x :: L, o :: O => do
    tick
    let R ← missT L O
    if o.isNone then return x.1 :: R else return R
  | _, _ => do tick; return []

/-- One screen call: the places of `Y` whose box `g` fails. -/
def askT (Q : Screen) (g : α → Box) (Y : List (ℕ × α)) : Steps (List ℕ) := do
  let B ← mapL (fun x => g x.2) Y
  let O ← Q.test B
  missT Y O

/-- The failures of one listed ordinary term at the date `d`. -/
def usualT (A : Array (Case (Notes ι))) (z : UsualS) (d : Bool) : Steps (List ℕ) := do
  let r ← rangeT A d z.box
  let S ← segT A r.1 (r.2 - r.1)
  let N ← filterL (fun x => !within (x.2.box d) z.box) S
  let Y ← filterL (fun x => within (x.2.box d) z.box) S
  let F ← askT z.screen (fun x => x.box d) Y
  let N' ← mapL Prod.fst N
  appendL N' F

/-! ### The four lines -/

/-- "An interval needs just a search for a nonzero jump inside it": the numbers of the intervals that are not inside one run.  Both lists are ordered, so one pass is enough. -/
def sweepT : List (ℕ × ℤ × ℤ) → List Piece → Steps (List ℕ)
  | [], _ => do tick; return []
  | _ :: _, [] => do tick; return []
  | v :: V, p :: P => do
    tick
    if p.2.1 < v.2.1 then sweepT (v :: V) P
    else
      let R ← sweepT V (p :: P)
      if v.2.2 ≤ p.2.1 then return R else return v.1 :: R
termination_by V P => V.length + P.length

/-- `I_d` or `J_d`. -/
def sideOf (a : Bool) (b : Box) : ℤ × ℤ := if a then (b.c₁, b.c₂) else (b.r₁, b.r₂)

/-- One of the tests (7), for the places `U` that are in the cell at the date `d` only. -/
def lineT (h : HighS ι) (d : Bool) (U : List (ℕ × Case (Notes ι))) (a s : Bool) : Steps (List ℕ) := do
  let P ← h.edge a s
  let V ← mapL (fun x => (x.1, sideOf a (x.2.box d))) U
  sweepT V P

/-! ### The layers -/

variable [DecidableEq ι]

/-- The entry of a layer in a note. -/
def lookT (c : ι) : Notes ι → Steps (Option ℤ)
  | [] => do tick; return none
  | x :: L => do
    tick
    if x.1 = c then return some x.2 else lookT c L

/-- "Keep layers with all four contacts": the places with their four contacts in the layer `c`. -/
def pickT (c : ι) : List (ℕ × Case (Notes ι)) → Steps (List (ℕ × Case (Notes ι) × StoredPair (StoredPair ℤ)))
  | [] => do tick; return []
  | x :: L => do
    tick
    let u₀ ← lookT c (x.2.note false false)
    let v₀ ← lookT c (x.2.note false true)
    let u₁ ← lookT c (x.2.note true false)
    let v₁ ← lookT c (x.2.note true true)
    let R ← pickT c L
    match u₀, v₀, u₁, v₁ with
    | some a, some b, some a', some b' => return (x.1, x.2, ⟨⟨a, b⟩, ⟨a', b'⟩⟩) :: R
    | _, _, _, _ => return R

/-- "For both dates screen the two differences on `I_d × P_d`, `P_d × J_d`", for one layer. -/
def layerT (W : List (ℕ × Case (Notes ι))) (l : LegS ι) : Steps (List ℕ) := do
  let K ← pickT l.name W
  let a ← askT l.first (fun x => ⟨(x.1.box false).r₁, (x.1.box false).r₂, x.2 false false, x.2 false true⟩) K
  let b ← askT l.first (fun x => ⟨(x.1.box true).r₁, (x.1.box true).r₂, x.2 true false, x.2 true true⟩) K
  let c ← askT l.last (fun x => ⟨x.2 false false, x.2 false true, (x.1.box false).c₁, (x.1.box false).c₂⟩) K
  let d ← askT l.last (fun x => ⟨x.2 true false, x.2 true true, (x.1.box true).c₁, (x.1.box true).c₂⟩) K
  let cd ← appendL c d
  let bcd ← appendL b cd
  appendL a bcd

/-- The results of a program for all members, joined. -/
def gatherT (g : α → Steps (List ℕ)) : List α → Steps (List ℕ)
  | [] => do tick; return []
  | a :: L => do
    tick
    let F ← g a
    let R ← gatherT g L
    appendL F R

/-- One date of a high cell: the places that meet it without being contained, and the places that are contained at this date only, with the four tests (7). -/
def aloneT (A : Array (Case (Notes ι))) (h : HighS ι) (d : Bool) : Steps (List ℕ) := do
  let r ← rangeT A d h.box
  let S ← segT A r.1 (r.2 - r.1)
  let N ← filterL (fun x => !within (x.2.box d) h.box) S
  let U ← filterL (fun x => within (x.2.box d) h.box && !within (x.2.box !d) h.box) S
  let F ← gatherT (fun x : Bool × Bool => lineT h d U x.1 x.2) [(false, false), (false, true), (true, false), (true, true)]
  let N' ← mapL Prod.fst N
  appendL N' F

/-- "Both date boxes in the same listed high cell." -/
def bothT (A : Array (Case (Notes ι))) (h : HighS ι) : Steps (List ℕ) := do
  let r ← rangeT A false h.box
  let S ← segT A r.1 (r.2 - r.1)
  let W ← filterL (fun x => within (x.2.box false) h.box && within (x.2.box true) h.box) S
  gatherT (layerT W) h.layers

/-! ### One raw factor -/

/-- The numbers of the places that fail. -/
def failsT (R : RawS ι) (A : Array (Case (Notes ι))) : Steps (List ℕ) := do
  let a ← gatherT (fun z => usualT A z false) R.usual
  let b ← gatherT (fun z => usualT A z true) R.usual
  let c ← gatherT (fun h => aloneT A h false) R.high
  let d ← gatherT (fun h => aloneT A h true) R.high
  let e ← gatherT (bothT A) R.high
  let de ← appendL d e
  let cde ← appendL c de
  let bcde ← appendL b cde
  appendL a bcde

def markT : List ℕ → Array Bool → Steps (Array Bool)
  | [], O => do tick; return O
  | i :: F, O => do
    let O' ← writeA O i false
    markT F O'

def listT (O : Array Bool) : ℕ → ℕ → Steps (List Bool)
  | _, 0 => do tick; return []
  | i, m + 1 => do
    tick
    let R ← listT O (i + 1) m
    return O.getD i true :: R

/-- **The tests at one raw factor**: `true` for each place that has passed. -/
def rawT (R : RawS ι) (L : List (Case (Notes ι))) : Steps (List Bool) := do
  let A ← toArrayL L
  let F ← failsT R A
  let l ← mapL (fun _ => true) L
  let O ← toArrayL l
  let M ← markT F O
  listT M 0 A.size

end RangeLIS.Curve
