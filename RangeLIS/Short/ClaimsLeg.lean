import RangeLIS.Short.ClaimsFan
import RangeLIS.Short.ClaimsDesk

/-!
# Short proof, contract 13: the program of a leg calculation

**Paper:** `sec:sizes` ("Each calculation is cut into groups …"), procedures *Event* and *Save* for one leg calculation, `lem:prices`, `lem:advance`.

**`legOf kit A`**: how a kit for desks (`LegKit`) and the programs of a group (`GMaker`) become a value of the contract `SMaker`.

| line of the text | here |
|---|---|
| "cut into groups after every `⌈m/g⌉` of its `m` points at birth … (If `m = 0`, there is one group.)" | `chunksT`, `cutsOf` |
| "a source on a cut belongs to the group west of it, and one on the western border to group 1" | `firstsT` |
| *Event*, line 1: those inside before those outside; a suspended unit leaves one ordinary term, started by lem:cold-desk | `LegState.act`, case `event`: groups, then `coldsT` |
| *Save*, line 1, 3 (in the groups) | case `finish`: `stepsT … finish`, and the new terms of suspensions |
| *Save*, line 4: *Advance*, "all with the old desk, the old terms and the finished helpers" | case `finish`: `kit.advance` |
| *Save*, line 5, 6 | case `renew`: `stepsT … renew`, then `coldsT` |
| the helper in a period: thm:calc | `LegState.side` |

A calculation without sources has nothing to do.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Screen)
open RangeLIS.Curve.Ind (Truth Place Seed)
open RangeLIS.Curve.Text (L)

/-! ### Cutting -/

/-- Pieces of `q ≥ 1` elements; `fuel ≥` length. -/
def chunksT {α : Type} (q : ℕ) : ℕ → List α → Steps (List (List α))
  | 0, _ => do tick; return []
  | fuel + 1, l => do
    tick
    match l with
    | [] => return []
    | x :: l =>
      let p ← takeL q (x :: l)
      let l' ← dropL q (x :: l)
      let r ← chunksT q fuel l'
      return p :: r

/-- The slot of the last point of each piece; the last cut is the eastern border. -/
def cutsOf (b : ℤ) : List (List PaperText.Below.Pt) → Steps (List ℤ)
  | [] => do tick; return [b]
  | [_] => do tick; return [b]
  | p :: q :: l => do
    let k ← lenL p
    let x ← dropL (k - 1) p
    let r ← cutsOf b (q :: l)
    return (x.headD (0, 0)).1 :: r

/-- The first name at the cut `c`: the sources have increasing heights, so decreasing slots. -/
def firstT (c : ℤ) : List PaperText.Below.Pt → ℤ → Steps ℤ
  | [], i => do tick; return i
  | v :: l, i => do
    tick
    if v.1 ≤ c then return i else firstT c l (i + 1)

/-- "(If `m = 0`, there is one group.)" -/
def oneAtLeast : List (List PaperText.Below.Pt) → List (List PaperText.Below.Pt)
  | [] => [[]]
  | p :: l => p :: l

/-- The pieces of the points, at least one, and the numbers of a calculation; `leg`: names are sorted by the cuts, otherwise all names have the first cut `0`. -/
def cutT (g : ℕ) (I : Place) (Z : List PaperText.Below.Pt) (leg : Bool) (src : List PaperText.Below.Pt) (i₀ i₁ : ℤ) : Steps (CalcData × List (List PaperText.Below.Pt)) := do
  let m ← lenL Z
  let Zs ← chunksT ((m + g - 1) / g) m Z
  let Zs := oneAtLeast Zs
  let cs ← cutsOf I.b Zs
  let fs ← if leg then stepsT (fun c => firstT c src i₀) cs else stepsT (fun _ => do tick; return i₀) cs
  let t ← lenL cs
  let cs ← toArrayL (I.a :: cs)
  let fs ← toArrayL ((if leg then i₁ + 1 else i₀) :: fs)
  return (⟨t, cs, fs, i₁⟩, Zs)

/-! ### Terms that are new -/

/-- All new terms of the groups, one after the other. -/
def coldsT {A : GMaker} {St : Type} (cold : St → (f j : ℕ) → TermView → Steps St) : ℕ → List (Seat A) → St → Steps St
  | _, [], s => do tick; return s
  | f, x :: l, s => do
    let s ← go x f x.new s
    coldsT cold (f + 1) l s
where
  go (x : Seat A) (f : ℕ) : List ℕ → St → Steps St
    | [], s => do tick; return s
    | j :: js, s => do
      tick
      let τ ← (A.view x.s).term j
      match τ with
      | some τ => let s ← cold s f j τ; go x f js s
      | none => go x f js s

/-- The view of the group `f = 1 … t`; there are no terms for other `f`. -/
def viewAt {A : GMaker} (xs : Array (Seat A)) (f : ℕ) : GView := match (if f = 0 then none else xs[f - 1]?) with
  | some x => x.view
  | none => idleG.view ()

/-! ### The program -/

/-- What is given to the group `f + 1` of a calculation; `f₀`, `f₁`: its first name, and the first name of the group before. -/
def seatGivenT (G : Given) (C : CalcData) (f : ℕ) (Z : List PaperText.Below.Pt) (leg : Bool) : Steps Given := do
  let src ← if leg then (do
    let l ← dropL (C.fst (f + 1) - G.i₀).toNat G.src
    takeL (C.fst f - C.fst (f + 1)).toNat l) else (do tick; return [])
  return ⟨G.N, G.sd, C.slab G.I (f + 1), Z, src, C.fst (f + 1), 0, 0⟩

/-- Birth of the groups `f + 1, …`. -/
def seatsT (A : GMaker) (G : Given) (C : CalcData) (leg : Bool) : ℕ → List (List PaperText.Below.Pt) → Steps (List (Seat A))
  | _, [] => do tick; return []
  | f, Z :: Zs => do
    let g ← seatGivenT G C f Z leg
    let x ← seatT A g
    let r ← seatsT A G C leg (f + 1) Zs
    return x :: r

/-- **The state of a leg calculation.** -/
structure LegState (kit : LegKit) (A : GMaker) where
  G : Given
  C : CalcData
  seats : Array (Seat A)
  st : kit.St
  /-- events since the last save; the last command was `finish` -/
  k : ℕ
  fin : Bool

variable {kit : LegKit} {A : GMaker}

/-- The parts, as thm:calc and lem:advance get them. -/
def LegState.parts (s : LegState kit A) : Parts := ⟨viewAt s.seats, fun f => if f = 0 then idleSide else (viewAt s.seats f).legs⟩

def legBirth (kit : LegKit) (A : GMaker) (G : Given) : Steps (LegState kit A) := do
  let p ← lenL G.src
  let r ← cutT G.N.g G.I G.Z true G.src G.i₀ (G.i₀ + p - 1)
  let xs ← seatsT A G r.1 true 0 r.2
  let s ← kit.birth G.sd.n false r.1 G.I G.Z G.src G.i₀
  let s ← coldsT (fun s f j τ => kit.cold G.sd.n s r.1 G.I f j τ) 1 xs s
  let xs ← toArrayL xs
  return ⟨G, r.1, xs, s, 0, false⟩

def LegState.act (s : LegState kit A) (D : ℕ) (c : Cmd) : Steps (LegState kit A) := do
  let n := s.G.sd.n
  let xs ← stepsT (Seat.step s.G.sd s.G.I.g D c) s.seats.toList
  let st ← coldsT (fun st f j τ => kit.cold n st s.C s.G.I f j τ) 1 xs s.st
  let xs ← toArrayL xs
  let s' : LegState kit A := { s with seats := xs, st := st }
  match c with
  | .event _ => return { s' with k := s.k + 1, fin := false }
  | .finish =>
    let st ← kit.advance n st s.C s.G.I s'.parts s.k
    return { s' with st := st, fin := true }
  | .renew => return { s' with k := 0, fin := false }

/-- The open programs `calcScreen` (thm:calc) and `inputScreen` (lem:inputs) as parameters, so that `legOf` and `lowOf` can run in tests with others. -/
structure Solvers where
  screen : {τ : Type} → ℕ → CalcData → ℤ → ℤ → Desk τ → Parts → ℕ → Screen
  input : ℕ → ℤ → ℤ → ℤ → Screen → ℕ → Steps Screen

/-- The real ones. -/
def solvers : Solvers := ⟨calcScreen, inputScreen⟩

/-- The matrix of the last profiles at the two dates. -/
def LegState.side (V : Solvers) (s : LegState kit A) : Side :=
  if s.fin then kit.last s.st else
  let K := kit.desk s.st (viewAt s.seats)
  let p := K.prof s.C.t
  if s.k = 0 then ⟨p, p, Curve.calmScreen, fun _ => return some 0⟩
  else ⟨p, p, V.screen s.G.sd.n s.C s.G.I.d s.G.I.e K s.parts s.k, fun _ => return none⟩

/-- A leg calculation from any kit and any groups, with given solvers. -/
def legWith (V : Solvers) (kit : LegKit) (A : GMaker) : SMaker where
  State := Option (LegState kit A)
  birth G := do
    tick
    match G.src with
    | [] => return none
    | _ => let s ← legBirth kit A G; return some s
  act s D c := do
    tick
    match s with
    | none => return none
    | some s => let s ← s.act D c; return some s
  side s := match s with
    | none => idleSide
    | some s => s.side V

/-- **A leg calculation from any kit and any groups.** -/
def legOf (kit : LegKit) (A : GMaker) : SMaker := legWith solvers kit A

/-! **lem:prices, lem:advance and the build for a leg calculation**, from the contract of the kit alone: `leg_ok` in `LegDone.lean`. -/

end RangeLIS.Short
