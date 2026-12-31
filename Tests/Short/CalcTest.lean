import Tests.Short.LegRunToys

/-!
# Short proof, thm:calc, test: `calcWith` with brute-force group programs

Random points in a slab with `t` groups (cuts may be equal, groups may be empty or without an event), and `k` events.  Three kinds: a leg calculation, a low one, one for a transfer.
**The toy group programs check each question** (order of the list, neighbours, sites, runs, constants, solved corners) and answer `bad` if something is wrong, so a wrong path or a wrong interval gives a wrong number at the end.  They and the toy screens refuse some boxes without a reason (`mood`).
Compared with brute force: values on ordered lists with repeated points, the constants of ordered boxes that may touch.
Planted errors (`Bug`) must be noticed.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul.Test

open Steps
open RangeLIS.Curve (Screen Box Piece)
open Toy (tr leg ints bad exactTest)

inductive Bug
  | none | site | runs | box | enter
  deriving DecidableEq

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648
def draw (s m : ℕ) : ℕ := s / 65536 % m

/-- One instance: tables of the profiles and of the transfers, `false`: at the save, `true`: now. -/
structure Inst where
  n : ℕ
  C : CalcData
  (d e : ℤ)
  F : Bool → ℕ → ℤ → ℤ → ℤ
  T : Bool → ℕ → ℤ → ℤ → ℤ

/-- A matrix as an array, so that it is computed once. -/
structure Tab where
  (i₀ i₁ d e : ℤ)
  A : Array ℤ
def mkTab (i₀ i₁ d e : ℤ) (f : ℤ → ℤ → ℤ) : Tab := ⟨i₀, i₁, d, e, ((ints i₀ i₁).flatMap fun i => (ints d e).map fun z => f i z).toArray⟩
def Tab.at_ (T : Tab) (i z : ℤ) : ℤ :=
  if T.i₀ ≤ i ∧ i ≤ T.i₁ ∧ T.d ≤ z ∧ z ≤ T.e then T.A.getD ((i - T.i₀).toNat * (T.e - T.d + 1).toNat + (z - T.d).toNat) bad else bad

variable (I : Inst)

def Inst.gap (f : ℕ) (i z : ℤ) : ℤ := I.F true f i z - I.F false f i z

/-- The least best site in the group `f`, now. -/
def Inst.site (f : ℕ) (i z : ℤ) : ℤ := ((ints I.d I.e).foldl (fun (b : Option (ℤ × ℤ)) x =>
  let v := I.F true (f - 1) i x + I.T true f x z
  match b with
  | some y => if y.2 < v then some (x, v) else b
  | Option.none => some (x, v)) Option.none).elim bad Prod.fst

def Inst.repOk (f : ℕ) (r : Rep) : Bool := decide (I.C.fst (f - 1) ≤ r.i ∧ r.i ≤ I.C.i₁ ∧ I.d ≤ r.z ∧ r.z ≤ I.e) && r.x == I.site f r.i r.z

def splitsB (g : ℤ → ℤ) (hi : ℤ) : ℤ → List Piece → Bool
  | lo, [] => decide (hi < lo)
  | lo, r :: rs => decide (r.1 = lo ∧ lo ≤ r.2.1 ∧ r.2.1 ≤ hi) && ((ints lo r.2.1).all fun i => g i == r.2.2) && splitsB g hi (r.2.1 + 1) rs

def Inst.questOk (f : ℕ) (q : Quest) : Bool :=
  decide (I.C.fst (f - 1) ≤ q.i ∧ q.i ≤ I.C.i₁ ∧ I.d ≤ q.z₁ ∧ q.z₁ ≤ q.z₂ ∧ q.z₂ ≤ I.e) &&
    q.lo.all (fun r => I.repOk f r && decide (r.i ≤ q.i ∧ r.z ≤ q.z₁)) && q.up.all (fun r => I.repOk f r && decide (q.i ≤ r.i ∧ q.z₂ ≤ r.z)) &&
    splitsB (I.gap (f - 1) q.i) (q.up.elim I.e Rep.x) (q.lo.elim I.d Rep.x) q.runs

def beforeB (q q' : Quest) : Bool := decide (q.i ≤ q'.i ∧ q.z₂ ≤ q'.z₁) && match q.up, q'.lo with
  | some r, some r' => decide (r.i ≤ r'.i ∧ r.z ≤ r'.z ∧ r.x ≤ r'.x)
  | _, _ => false

def allPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: l => l.all (p x) && allPairs p l

def runsB (g : ℤ → ℤ) (l h : ℤ) : List Piece := (ints l h).foldr (fun i L => match L with
  | x :: L => if g i = x.2.2 then (i, x.2.1, x.2.2) :: L else (i, i, g i) :: x :: L
  | [] => [(i, i, g i)]) []

/-- Some boxes are refused without a reason. -/
def moody (m : ℕ) (b : Box) : Bool := m != 0 && (rnd (b.r₁.natAbs * 7919 + b.c₂.natAbs * 104729 + b.c₁.natAbs * 31 + b.r₂.natAbs + m) / 65536) % 4 == 0

def orderedB (L : List Box) : Bool := allPairs (fun a b => decide (a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁)) L

def toyTrio (bug : Bug) (m : ℕ) : Trio Unit where
  points Y qs :=
    let ok := qs.all (I.questOk Y.f) && qs.all (fun q => decide (q.z₁ = q.z₂)) && allPairs beforeB qs
    return qs.map fun q => let x := I.site Y.f q.i q.z₁
      ⟨q.i, q.z₁, if ok then (if bug = .site then min I.e (x + 1) else x) else bad, I.F true Y.f q.i q.z₁, Option.none⟩
  boxes Y qs :=
    let one := fun q : Block => (I.repOk Y.f q.fst && I.repOk Y.f q.lst) && decide (q.fst.i = q.B.r₁ ∧ q.lst.i = q.B.r₂ ∧ q.fst.z = q.B.c₁ ∧ q.lst.z = q.B.c₂ ∧ q.B.r₁ ≤ q.B.r₂ ∧ q.B.c₁ ≤ q.B.c₂ ∧ q.fst.x ≤ q.lst.x) &&
      (ints q.B.r₁ q.B.r₂).all fun i => (ints q.fst.x q.lst.x).all fun x => I.gap (Y.f - 1) i x == q.ξ₁
    let ok := qs.all one && orderedB (qs.map Block.B)
    return qs.map fun q => if ok then (if moody m q.B then Option.none else (exactTest (I.gap Y.f) q.B).map fun c => if bug = .box then c + 1 else c) else some bad
  intervals Y qs :=
    let ok := qs.all (I.questOk Y.f) && allPairs beforeB qs
    return qs.map fun q => if ok then (runsB (I.gap Y.f q.i) q.z₁ q.z₂).map (fun p => if bug = .runs then (p.1, p.2.1, p.2.2 + 1) else p) else [(q.z₁, q.z₂, bad)]

/-- The screen of the profiles at the first cut `f`. -/
def enterS (bug : Bug) (m f : ℕ) : Screen :=
  let here := fun i z : ℤ => decide (I.C.fst f ≤ i ∧ (f = 0 ∨ i < I.C.fst (f - 1)) ∧ i ≤ I.C.i₁ ∧ I.d ≤ z ∧ z ≤ I.e)
  let D := fun i z => if bug = .enter then I.gap f i z + 1 else I.gap f i z
  { points := fun L => return L.map fun x => if L.all (fun x => here x.1 x.2) && allPairs (fun a b : ℤ × ℤ => decide (a.1 ≤ b.1 ∧ a.2 ≤ b.2)) L then D x.1 x.2 else bad
    test := fun L => return L.map fun b => if L.all (fun b => here b.r₁ b.c₁ && here b.r₂ b.c₂) && orderedB L then (if moody m b then Option.none else exactTest D b) else some bad }

def toyParts (bug : Bug) (m : ℕ) : Parts := ⟨fun _ => idleG.view (), fun f => { idleSide with diff := enterS I bug m f }⟩
def noDesk : Desk Unit :=
  let o : OldRow.Old Unit := ⟨fun _ => ⟨fun _ _ => return (0, 0), fun _ _ _ _ => return ()⟩, fun _ => return (), fun _ _ => return 0, fun _ _ => return 0⟩
  ⟨fun _ _ _ => return bad, fun _ _ => o, fun _ _ _ => o, fun _ _ _ => o, fun _ _ _ _ _ _ _ => return (0, 0)⟩

end RangeLIS.Short.Calcul.Test
