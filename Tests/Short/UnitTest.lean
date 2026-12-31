import RangeLIS.Short.UnitTree
import Tests.Short.ClockTest

/-!
# Tests of the program of a group with toy units

The units answer by brute force from their own list of points and their own events; so a wrong command, a wrong date or a wrong list of points shows as a wrong answer.  After every command everything that `GView.Good`, `Fresh`, `Stays` say about values is compared with brute force from the points of the whole group.
The toy leaf has one term for each node of a binary tree of heights, and changes the names of its terms at each `renew` for a place that depends on the date; so it reports new names on its own, too.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Test

open Steps
open RangeLIS.PaperText.Below (Ev)

/-- A toy: points at its last save, points now, a generation for names. -/
structure Toy where
  G : Given
  a : List PaperText.Below.Pt
  b : List PaperText.Below.Pt
  k : ℕ
  gen : ℕ
  vs : List ℤ

def Toy.birth (G : Given) : Toy := ⟨G, G.Z, G.Z, 0, 0, []⟩
def Toy.act (s : Toy) (D : ℕ) : Cmd → Toy
  | .event v => if s.G.I.d < v.c.2 ∧ v.c.2 ≤ s.G.I.e ∧ s.G.I.a < v.c.1 ∧ v.c.1 ≤ s.G.I.b then { s with b := onePt s.b v, k := s.k + 1, vs := v.c.2 :: s.vs } else { s with b := (0, 0) :: s.b }
  | .finish => s
  | .renew => { s with a := s.b, k := 0, gen := if D % 3 = 0 then s.gen + 1 else s.gen, vs := [] }

def omega : ℤ := 10000
def tr (Z : List PaperText.Below.Pt) (a b : ℤ) : ℤ → ℤ → ℤ := transfer Z a b omega

def exact (f : ℤ → ℤ → ℤ) (b : Curve.Box) : Option ℤ :=
  let c := f b.r₁ b.c₁
  if (List.range (b.r₂ - b.r₁ + 1).toNat).all fun i => (List.range (b.c₂ - b.c₁ + 1).toNat).all fun j => f (b.r₁ + i) (b.c₁ + j) = c then some c else none

def sideOf (f g : ℤ → ℤ → ℤ) : Side :=
  let h := fun p z => g p z - f p z
  ⟨fun p z => return f p z, fun p z => return g p z, ⟨mapL fun x => h x.1 x.2, mapL (exact h)⟩, fun b => return exact h b⟩

def rowsOf (Z : List PaperText.Below.Pt) (X₀ X₁ : ℤ) : List ℤ := ((List.range (X₁ - X₀ + 1).toNat).map fun i : ℕ => X₀ + i).filter fun x => x = X₁ ∨ Z.any fun c => c.2 = x + 1

def Toy.side (s : Toy) : Side := sideOf (tr s.a s.G.I.a s.G.I.b) (tr s.b s.G.I.a s.G.I.b)
def Toy.legs (s : Toy) : Side :=
  let f := fun Z => Curve.legSecond Z s.G.I.b (source' s.G.src s.G.i₀) omega
  sideOf (f s.a) (f s.b)

/-- The boxes of a leaf: nodes of the tree on `[d, e]`; `true`: a single height. -/
def boxes : ℕ → ℤ → ℤ → List (Pass.Term × Bool)
  | 0, d, _ => [(⟨d, d, d, d⟩, true)]
  | f + 1, d, e => if e ≤ d then [(⟨d, d, d, d⟩, true)] else
      let μ := (d + e + 1) / 2
      (⟨d, μ - 1, μ, e⟩, false) :: (boxes f d (μ - 1) ++ boxes f μ e)

def Toy.terms (s : Toy) (cross : Bool) : List (ℕ × TermView) :=
  let bs := if cross then [(⟨s.G.I.d, s.G.mid - 1, s.G.mid, s.G.I.e⟩, false)] else boxes 9 s.G.I.d s.G.I.e
  bs.zipIdx.map fun x => (2 * x.2 + (s.gen + x.2 / 2) % 2, ⟨x.1.1, x.1.2, .ord s.side, rowsOf s.a x.1.1.X₀ x.1.1.X₁, 1, s.a.length⟩)

def hit (s : Toy) (t : Pass.Term) : Bool := s.vs.any fun y => decide (t.X₀ < y ∧ y ≤ t.C₁)

def toyG (cross : Bool) : GMaker where
  State := Toy
  birth G := return Toy.birth G
  act s D c :=
    let s' := s.act D c
    let l := (s.terms cross).map Prod.fst
    return (s', ((s'.terms cross).map Prod.fst).filter fun j => ¬ l.contains j)
  view s :=
    let T := s.terms cross
    { all := return T.map Prod.fst
      term := fun j => return (T.find? fun x => x.1 = j).map Prod.snd
      ends := fun z => return (T.filter fun x => x.2.box.C₀ ≤ z ∧ z ≤ x.2.box.C₁).map Prod.fst
      sites := fun z => return (T.filter fun x => x.2.box.X₀ ≤ z ∧ z ≤ x.2.box.X₁).map Prod.fst
      marked := return (T.filter fun x => hit s x.2.box).map Prod.fst
      legs := idleSide }

def toyS (legs : Bool) : SMaker where
  State := Toy
  birth G := return Toy.birth G
  act s D c := return s.act D c
  side s := if legs then s.legs else s.side

def toys : Makers := ⟨toyG false, toyG true, toyS true, toyS true, toyS true, toyS false⟩

/-- The life of the group `(a, b] × [d, e]` in a history, born at the date `D₀`, with saves at the multiples of `p` if there was an event. -/
def lifeOf (n S g D₀ p mode s m : ℕ) (a b d e : ℤ) (src : List PaperText.Below.Pt) : Life :=
  let P := (points n s).filter fun c => c.1 % 4 ≠ 0
  let es := events n n mode m s P
  let inn := fun c : PaperText.Below.Pt => decide (a < c.1 ∧ c.1 ≤ b ∧ d < c.2 ∧ c.2 ≤ e)
  let Z := ((es.take D₀).foldl onePt P).filter inn
  let r := ((es.zipIdx 1).drop D₀).foldl (fun (x : List (ℕ × Cmd) × Bool) v =>
    let c := inn v.1.c
    let l := if c then (v.2, Cmd.event v.1) :: x.1 else x.1
    if v.2 % p = 0 ∧ (c || x.2) then ((v.2, .renew) :: (v.2, .finish) :: l, false) else (l, c || x.2)) ([], false)
  ⟨⟨⟨S, g, 3⟩, ⟨n, n, #[]⟩, ⟨false, a, b, d, e, D₀⟩, Z, src, 1, 0, 0⟩, r.1.reverse, es.length⟩

def same (l l' : List ℕ) : Bool := l.all l'.contains && l'.all l.contains && l.eraseDups.length = l.length && l.length = l'.length

def zs (d e : ℤ) : List ℤ := (List.range (e - d + 1).toNat).map fun i : ℕ => d + i

/-- All that is wrong with a view: codes. -/
def wrong (V : GView) (r : Life) (a b : List PaperText.Below.Pt) (own : List Ev) : List ℕ :=
  let I := r.G.I
  let H := zs I.d I.e
  let all := V.all.val
  let ts := all.filterMap fun j => (V.term j).val.map fun τ => (j, τ)
  let old := tr a I.a I.b; let new := tr b I.a I.b
  let one := H.any fun z => H.any fun x => x ≤ z ∧ (ts.filter fun t => decide (t.2.box.X₀ ≤ x ∧ x ≤ t.2.box.X₁ ∧ t.2.box.C₀ ≤ z ∧ z ≤ t.2.box.C₁)).length ≠ 1
  let bad := ts.any fun t => match t.2.body with
    | .high _ => true
    | .ord s => (zs t.2.box.X₀ t.2.box.X₁).any fun x => (zs t.2.box.C₀ t.2.box.C₁).any fun z =>
        (s.old x z).val ≠ old x z ∨ (s.new x z).val ≠ new x z ∨ (s.diff.points [(x, z)]).val ≠ [new x z - old x z]
  let ends := H.any fun z => ¬ same (V.ends z).val ((ts.filter fun t => decide (t.2.box.C₀ ≤ z ∧ z ≤ t.2.box.C₁)).map Prod.fst)
  let sites := H.any fun z => ¬ same (V.sites z).val ((ts.filter fun t => decide (t.2.box.X₀ ≤ z ∧ z ≤ t.2.box.X₁)).map Prod.fst)
  let mark := (ts.filter fun t => (own.any fun v => decide (t.2.box.X₀ < v.c.2 ∧ v.c.2 ≤ t.2.box.C₁)) != V.marked.val.contains t.1).length
  let legs := (List.range r.G.src.length).any fun i => H.any fun z =>
    let v := source' r.G.src r.G.i₀ (r.G.i₀ + i)
    let f := fun Z => source Z I.b omega v z
    (V.legs.old (r.G.i₀ + i) z).val ≠ f a ∨ (V.legs.new (r.G.i₀ + i) z).val ≠ f b
  [if ¬ same all all then 1 else 0, if ts.length ≠ all.length then 2 else 0, if one then 3 else 0, if bad then 4 else 0, if ends then 5 else 0, if sites then 6 else 0, if mark > 0 then 7 else 0, if legs then 8 else 0].filter (· ≠ 0)

/-- Codes 10 …: the names after a command. -/
def moved (V V' : GView) (new : List ℕ) (a : List PaperText.Below.Pt) : List ℕ :=
  let l := V.all.val; let l' := V'.all.val
  let rows := new.any fun j => match (V'.term j).val with
    | some τ => τ.rows ≠ rowsOf a τ.box.X₀ τ.box.X₁ ∨ τ.points < (a.filter fun c => decide (τ.box.X₀ < c.2 ∧ c.2 ≤ τ.box.C₁)).length
    | none => true
  let stay := l'.any fun j => !new.contains j && match (V.term j).val, (V'.term j).val with
    | some τ, some τ' => decide ((τ.box.X₀, τ.box.X₁, τ.box.C₀, τ.box.C₁) ≠ (τ'.box.X₀, τ'.box.X₁, τ'.box.C₀, τ'.box.C₁) ∨ τ.size ≠ τ'.size)
    | _, _ => true
  [if ¬ same new new then 10 else 0, if new.any l.contains then 11 else 0, if rows then 12 else 0, if stay then 13 else 0, if ¬ new.all l'.contains then 14 else 0].filter (· ≠ 0)

structure Tally where
  bad : List ℕ
  sus : ℕ
  susSave : ℕ
  fresh : ℕ
  empty : ℕ
  units : ℕ
  ages : ℕ

/-- Play a life and compare; count suspensions at events and at saves, new names after the birth, saves with a unit without events, units; differences to `clock`. -/
def check (u : ℕ) (r : Life) : Tally :=
  let A := groupWith (fun _ => paper u) toys
  let s₀ := (A.birth r.G).val
  let x := r.cs.foldl (fun (x : A.State × Clock.State × List PaperText.Below.Pt × List PaperText.Below.Pt × List Ev × Tally) c =>
    let (s, t, a, b, own, q) := x
    let s' := (A.act s c.1 c.2).val
    let t' := State.step (paper u) r.G t c
    let b' := match c.2 with | .event v => onePt b v | _ => b
    let own' := match c.2 with | .event v => v :: own | .renew => [] | _ => own
    let a' := match c.2 with | .renew => b | _ => a
    let us := fun (s : UState toys) => (s.tree.gatherU ++ s.start.toList)
    let nsus := fun s => ((us s).filter UPart.sus).length
    let U := us s'.1; let P := t'.parts
    let diff := if U.map (fun U => ((U.G.I.d, U.G.I.e, U.G.Z.map (fun c => 1000 * c.1 + c.2), U.k, U.age, U.sus) : ℤ × ℤ × List ℤ × ℕ × ℕ × Bool)) = P.map (fun U => ((U.G.I.d, U.G.I.e, U.G.Z.map (fun c => 1000 * c.1 + c.2), U.k, U.age, U.sus.isSome) : ℤ × ℤ × List ℤ × ℕ × ℕ × Bool)) then 0 else 1
    (s'.1, t', a', b', own', { q with
      bad := q.bad ++ wrong (A.view s'.1) r a' b' own' ++ moved (A.view s) (A.view s'.1) s'.2 a'
      sus := q.sus + if c.2.event?.isSome then nsus s'.1 - nsus s else 0
      susSave := q.susSave + if c.2.isFinish then nsus s'.1 - nsus s else 0
      fresh := q.fresh + s'.2.length
      empty := q.empty + if c.2.isFinish ∧ U.any (fun U => U.k = 0) then 1 else 0
      units := max q.units U.length
      ages := q.ages + diff })) (s₀, State.birth r.G, r.G.Z, r.G.Z, [], ⟨wrong (A.view s₀) r r.G.Z r.G.Z [], 0, 0, 0, 0, 0, 0⟩)
  x.2.2.2.2.2

def Tally.show (t : Tally) : List ℕ := t.bad.eraseDups ++ [777, t.bad.length, t.sus, t.susSave, t.fresh, t.empty, t.units, t.ages]

/-- Sums over many cases: wrong answers, suspensions at events, at saves, new names, saves with a unit without events, differences to `clock`; and the codes. -/
def many (l : List Tally) : List ℕ × List ℕ :=
  ([(l.map fun t => t.bad.length).sum, (l.map (·.sus)).sum, (l.map (·.susSave)).sum, (l.map (·.fresh)).sum, (l.map (·.empty)).sum, (l.map (·.ages)).sum, l.length], (l.flatMap (·.bad)).eraseDups)

def cases (n q m : ℕ) (e : ℤ) (src : List PaperText.Below.Pt) (f : ℕ) : List Tally := (List.range q).map fun i => check (2 + i % 3) (lifeOf n (1 + i % 3) 2 (i % 13) (3 + i % 7) (i % 3) (i + f) m (i % 4) (n - i % 3) (i % 5) (e - i % 4) (if i % 2 = 0 then [] else src))

#eval many (cases 19 14 30 18 [(16, 4), (9, 6), (6, 12), (6, 14)] 0)
#eval many (cases 23 10 30 22 [(20, 4), (9, 6), (6, 12)] 100)

end RangeLIS.Short.Clock.Test
