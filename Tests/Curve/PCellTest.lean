import RangeLIS.Curve.PCellKit
import Tests.Curve.PTest

/-!
# Runs of the high cell on random small histories, against brute force, with planted errors

**Paper:** `lem:high-step`.

The groups are played by `naive`: it keeps the points of its slab at every date and computes the services by brute force **from the family that is lent** (`Lent.read`, `Lent.out`) and its own points.  So a wrong profile, a wrong place, a wrong event or a wrong role gives a wrong answer.  At `expose L` it also compares the new lent family with the old one plus `L` (`State.bad`).

`run` gives the numbers of wrong and of all comparisons for: the legs at the adoptions (`stand`, `rA`, `rC`), `Adopted.now` at all dates, `Adopted.near` for all pairs of dates in a period (`some c` must be right), the private captures at all dates (`grab`), the changes `turned` with the R1 index, and the exposed families.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall.Test

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Pass.Test (best)
open RangeLIS.Curve.Pass (Hit Desk)

/-! ### Brute force -/

/-- The longest chain of the points (by increasing slot) with slots in `(a, b]` and heights in `(x, j]`, for `j = 0 … n`. -/
def lens (n : ℕ) (Z : List Point) (a b x : ℤ) : Array ℤ :=
  Z.foldl (fun v c => if a < c.1 ∧ c.1 ≤ b ∧ x < c.2 then let u := v[(c.2 - 1).toNat]! + 1; v.mapIdx fun j w => if c.2 ≤ (j : ℤ) then max w u else w else v) (Array.replicate (n + 1) 0)

def chain (n : ℕ) (Z : List Point) (a b x j : ℤ) : ℤ := if x ≤ j then (lens n Z a b x)[j.toNat]! else 0

/-! ### A group by brute force -/

structure Naive where
  n : ℕ
  I : Place
  pts : List (ℕ × List Point)
  starts : List ℕ
  bad : ℕ

def Naive.at_ (s : Naive) (t : ℕ) : List Point := ((s.pts.find? fun q => q.1 ≤ t).map Prod.snd).getD []

def insertAt (c : Point) : List Point → List Point
  | [] => [c]
  | q :: L => if c.1 < q.1 then c :: q :: L else q :: insertAt c L

def change (v : Ev) (Z : List Point) : List Point := if v.ins then insertAt v.c Z else Z.filter fun q => q ≠ v.c

def Naive.desk (q : Lent) (s : Naive) (π t : ℕ) : Desk (Notes ℕ) :=
  let T : Array (Array ℤ) := ((List.range (s.n + 1)).map fun x => lens s.n (s.at_ t) s.I.a s.I.b x).toArray
  let g (i x : ℤ) : ℤ := (q.read π i x).val
  let win (i j : ℤ) (f : ℤ → ℤ) : ℤ × ℤ := best (fun x => f x + (T[x.toNat]!)[j.toNat]!) (q.low i).val j
  let ice (i j : ℤ) : ℤ × ℤ := win i j (g i)
  let hit (v : ℤ × ℤ) : Hit (Notes ℕ) := ⟨v.1, v.2, []⟩
  let gap (i j : ℤ) : ℤ := (ice i j).1 - (q.out π i j).val
  Desk.mk (fun L => ⟨L.map fun p => hit (win p.i p.j fun x => if p.x₀ ≤ x ∧ x ≤ p.x₁ then (p.runs.find? fun q => q.1 ≤ x ∧ x ≤ q.2.1).elim (-1000) (·.2.2) + g p.i x else -1000), L.length + 1⟩)
    (fun L => ⟨L.map fun x => hit (ice x.1 x.2), L.length + 1⟩) (fun i j => q.out π i j)
    (Screen.mk (fun L => ⟨L.map fun x => gap x.1 x.2, L.length + 1⟩)
      (fun L => ⟨L.map fun b => (match RangeLIS.Curve.Pass.Test.pieces (gap b.r₁) b.c₁ b.c₂ with
        | [p] => if (List.range (b.r₂ - b.r₁ + 1).toNat).all fun k => (List.range (b.c₂ - b.c₁ + 1).toNat).all fun m =>
            decide (b.c₁ + m < (q.low (b.r₁ + k)).val ∨ gap (b.r₁ + k) (b.c₁ + m) = p.2.2) then some p.2.2 else none
        | _ => none), L.length + 1⟩))

/-- Is the difference of the raw scores between `s` and `t` constant on the box? -/
def Naive.flat (s : Naive) (u t : ℕ) (b : Box) : Bool :=
  let d := ((List.range (b.r₂ - b.r₁ + 1).toNat).map fun k => b.r₁ + (k : ℤ)).flatMap fun x => ((List.range (b.c₂ - b.c₁ + 1).toNat).map fun k => b.c₁ + (k : ℤ)).filterMap fun j =>
    if x ≤ j then some (chain s.n (s.at_ t) s.I.a s.I.b x j - chain s.n (s.at_ u) s.I.a s.I.b x j) else none
  d.all fun v => decide (v = d.headD 0)

/-- The family at the new date is the old one plus `L`. -/
def Naive.fits (q : Lent) (s : Naive) (D : ℕ) (L : List Shift) : ℕ :=
  match s.starts with
  | [] => if L = [] ∧ D = s.I.D₀ then 0 else 1
  | π :: _ => ((List.range (q.n₁ - q.n₀ + 1).toNat).map fun k => q.n₀ + (k : ℤ)).foldl (fun a i =>
      a + ((List.range (s.I.e - (q.low i).val + 1).toNat).filter fun k => let x := (q.low i).val + (k : ℤ); decide ((q.read D i x).val ≠ (q.read π i x).val + nameLine L i x)).length) 0

/-- The group; `late`: a planted error, it does not hear of an event. -/
def naive (late : Bool) : Maker where
  State := Naive
  Cap := Unit
  birth sd I Z := return ⟨sd.n, I, [(I.D₀, Z)], [], if Z.all fun c => decide ((I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e) then 0 else 1⟩
  act q s D c := match c with
    | .event v => return if late then s else { s with pts := (D, change v (s.at_ D)) :: s.pts, bad := s.bad + if s.I.a < v.c.1 ∧ v.c.1 ≤ s.I.b ∧ s.I.d < v.c.2 ∧ v.c.2 ≤ s.I.e then 0 else 1 }
    | .expose L => return { s with starts := D :: s.starts, bad := s.bad + s.fits q D L }
    | .open_ _ _ => return s
  test s u t L := return L.map fun x => s.flat u t (x.box false) && s.flat u t (x.box true)
  desk q s π t := s.desk q π t
  capture _ _ := return ()
  block _ := ⟨0, fun _ => (⟨0, 0, 0, 0, 0, fun _ _ => return 0⟩ : Low.Plain).ops, fun _ => return [], fun _ => return []⟩
  door _ _ := ⟨fun _ _ => return (⟨0, ⟨0, 0, 0, 0⟩⟩, .high), fun _ _ _ => return 0, fun _ _ => return [], fun _ => return [], fun _ _ _ _ => return none, fun _ _ _ _ => return [], fun _ _ _ => return [], fun _ _ _ => return []⟩

/-! ### A random history -/

structure Story where
  n : ℕ
  q : Plot
  /-- the points of the slab with heights in the span, at the dates from the birth on -/
  pts : Array (List Point)
  /-- the events on the span with their dates -/
  evs : List (ℕ × Ev)

def draw (st : StdGen) (lo hi : ℕ) : ℕ × StdGen := randNat st lo hi

/-- `ev` dates after the birth; `H`: the period; `Q`: the layers. -/
def story (n ev H Q seed : ℕ) : Story := Id.run do
  let mut st := mkStdGen seed
  let mut Z : List Point := []
  let take (st : StdGen) (lo hi : ℕ) := randNat st lo hi
  for k in [1 : n + 1] do
    let (h, st') := take st 1 (n + n / 4); st := st'
    if h ≤ n ∧ Z.all (fun c => decide (c.2 ≠ (h : ℤ))) then Z := Z ++ [((k : ℤ), (h : ℤ))]
  let (r₁, st') := take st 0 2; st := st'
  let (r₂, st') := take st r₁ (n / 2 - 1); st := st'
  let (c₁, st') := take st (n / 2) (n - 2); st := st'
  let (c₂, st') := take st c₁ n; st := st'
  let (a, st') := take st 0 1; st := st'
  let (b, st') := take st (n - 1) n; st := st'
  let mut χ : Array ℕ := #[]
  for _ in [0 : Q] do
    let (x, st') := take st 0 1000; st := st'
    χ := χ.push x
  let S := 2
  let N : Num := ⟨S, 2, 2, 2, 2, 2, 2, 2, 2, 1⟩
  let D₀ := 3
  let sees (c : Point) : Bool := decide (((a : ℤ) < c.1 ∧ c.1 ≤ b) ∧ (r₁ : ℤ) < c.2 ∧ c.2 ≤ c₂)
  let fx : Fix := ⟨N, ⟨n, n, χ⟩, 11, ⟨false, a, b, 0, n, 0⟩⟩
  let q : Plot := ⟨fx, ⟨r₁, r₂, c₁, c₂⟩, H * S ^ 2, D₀, Z.filter sees⟩
  let mut P : Array (List Point) := #[Z.filter sees]
  let mut E : List (ℕ × Ev) := []
  for k in [0 : ev] do
    let (s, st') := take st 1 n; st := st'
    let (h, st') := take st 1 n; st := st'
    let v? : Option Ev := match Z.find? fun c => decide (c.1 = (s : ℤ)) with
      | some c => some ⟨c, false⟩
      | none => if Z.all (fun c => decide (c.2 ≠ (h : ℤ))) then some ⟨((s : ℤ), (h : ℤ)), true⟩ else none
    match v? with
    | some v => do
      Z := change v Z
      if sees v.c then E := E ++ [(D₀ + k + 1, v)]
    | none => pure ()
    P := P.push (Z.filter sees)
  return ⟨n, q, P, E⟩

def Story.at_ (s : Story) (t : ℕ) : List Point := s.pts[t - 3]!

/-- The cell after all events; `skip`: a planted error in the cell. -/
def Story.cell (s : Story) (late : Bool) : Cell (naive late) := s.evs.foldl (fun c v => (eventT v.1 v.2 c).val) (birthT s.q).val

/-! ### Comparisons -/

abbrev Tally := ℕ × ℕ

def tally (L : List Bool) : Tally := ((L.filter not).length, L.length)
def Tally.add (a b : Tally) : Tally := (a.1 + b.1, a.2 + b.2)
def sumBy {α : Type} (L : List α) (f : α → Tally) : Tally := L.foldl (fun a x => a.add (f x)) (0, 0)

def ints (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map fun k => a + (k : ℤ)
def pairs (a b c d : ℤ) : List (ℤ × ℤ) := (ints a b).flatMap fun x => (ints c d).map fun y => (x, y)

variable {A : Maker}

/-- The extended legs by brute force, first index `x` or `p`; `two`: the second one. -/
def truth (s : Story) (l : Layer A) (two : Bool) (t : ℕ) : Array (Array ℤ) :=
  let Z := s.at_ t
  let I := s.q.fx.I
  let L : ℤ := slope s.q.fx
  let all := (List.range (s.n + 1)).map fun x => (x : ℤ)
  if two then (l.lay.ps.map fun c => let v := lens s.n Z c.1 I.b c.2; (all.map fun j => if c.2 ≤ j then v[j.toNat]! else -L * (c.2 - j)).toArray)
  else (all.map fun x => let v := l.lay.ps.map fun c => (c.2, chain s.n Z I.a c.1 x c.2); v.map fun w => if x ≤ w.1 then w.2 else -L * (x - w.1)).toArray

def look (T : Array (Array ℤ)) (x y : ℤ) : ℤ := (T[x.toNat]!)[y.toNat]!

/-- One leg of one layer with its true values at all dates. -/
structure One (A : Maker) where
  γ : ℕ
  l : Layer A
  two : Bool
  r : Box
  tab : Array (Array (Array ℤ))
  ad : List ℕ
  leg : Adopted
  read : ℕ → Entry

def One.val (o : One A) (t : ℕ) : ℤ → ℤ → ℤ := look o.tab[t - 3]!

def legs (s : Story) (c : Cell A) : List (One A) :=
  let z := s.q.dom
  c.lays.zipIdx.flatMap fun x => [false, true].map fun two =>
    let L := x.1.stand c.fx x.2
    ⟨x.2, x.1, two, if two then ⟨L.p₀, L.p₁, z.c₁, z.c₂⟩ else ⟨z.r₁, z.r₂, L.p₀, L.p₁⟩, ((List.range s.pts.size).map fun t => truth s x.1 two (t + 3)).toArray,
      (List.range (x.1.two.log.size + 1)).filterMap fun i => (x.1.two.log.get i).val.map Prod.fst, if two then L.C else L.A, if two then L.rC else L.rA⟩

/-- An ordered list of boxes over the whole domain: cut both axes into `k` parts, take the diagonal of the parts. -/
def stairs (k : ℕ) (r : Box) : List Box := (List.range k).filterMap fun m =>
  let f (a b : ℤ) (m : ℕ) : ℤ := a + (b - a + 1) * m / k
  let B : Box := ⟨f r.r₁ r.r₂ m, f r.r₁ r.r₂ (m + 1) - 1, f r.c₁ r.c₂ m, f r.c₁ r.c₂ (m + 1) - 1⟩
  if B.r₁ ≤ B.r₂ ∧ B.c₁ ≤ B.c₂ then some B else none

def cellsOf (b : Box) : List (ℤ × ℤ) := pairs b.r₁ b.r₂ b.c₁ b.c₂

def soundBox (D : ℤ → ℤ → ℤ) (b : Box) : Option ℤ → Bool
  | none => true
  | some c => (cellsOf b).all fun x => decide (D x.1 x.2 = c)

/-- Two dates `u ≤ t` of one period. -/
def spans (s : Story) (o : One A) : List (ℕ × ℕ) :=
  (List.range s.pts.size).flatMap fun u => (List.range' u (s.pts.size - u)).filterMap fun t =>
    let i := (o.l.two.log.find (u + 3)).val
    if o.ad[i + 1]?.all fun w => decide (t + 3 ≤ w) then some (u + 3, t + 3) else none

/-- `[reads at adoptions, now, near, flags without a cause / flags, private captures, index of a completed period, exposed families, points]`, each as `(wrong, all)`. -/
def run (late : Bool) (s : Story) : List Tally :=
  let c := s.cell late
  let O := legs s c
  let dates := (List.range s.pts.size).map (· + 3)
  [ sumBy O fun o => sumBy o.ad fun t => tally ((cellsOf o.r).map fun x => decide ((o.read t x.1 x.2).val = o.val t x.1 x.2)),
    sumBy O fun o => sumBy dates fun t => sumBy (stairs 4 o.r) fun b =>
      let P := [(b.r₁, b.c₁), (b.r₁, b.c₂), (b.r₂, b.c₂)]
      let R := (o.leg.now t P).val
      tally ((P.zip R).map (fun x => decide (x.2 = o.val t x.1.1 x.1.2)) ++ [decide (R.length = P.length)]),
    sumBy O fun o => sumBy (spans s o) fun x => sumBy [1, 3] fun k => let B := stairs k o.r
      let R := (o.leg.near x.1 x.2 B).val
      tally ((B.zip R).map (fun y => soundBox (fun p q => o.val x.2 p q - o.val x.1 p q) y.1 y.2) ++ [decide (R.length = B.length)]),
    sumBy O fun o => sumBy (spans s o) fun x => sumBy [1, 3] fun k => let B := stairs k o.r
      let R := (o.leg.near x.1 x.2 B).val
      let f := (B.zip R).filter fun y => y.2.isNone
      (if s.evs.all fun v => decide (v.1 ≤ x.1 ∨ x.2 < v.1) then f.length else 0, f.length),
    sumBy dates fun t => let G := ((kit (naive late)).grab c t).val
      sumBy O fun o => let R := (kit (naive late)).leg G o.γ
        tally ((cellsOf o.r).map fun x => decide (((if o.two then R.2 else R.1) x.1 x.2).val = o.val t x.1 x.2)),
    sumBy O fun o => sumBy (o.ad.zip o.ad.tail).zipIdx fun x =>
      let D : ℤ → ℤ → ℤ := fun p q => o.val x.1.2 p q - o.val x.1.1 p q
      sumBy (stairs 3 o.r ++ [o.r] ++ (cellsOf o.r).map fun q => ⟨q.1, q.1, q.2, q.2⟩) fun b =>
        tally [let w := (o.leg.index x.2 b).val; soundBox D b w && (w.isSome || !soundBox D b (some (D b.r₁ b.c₁)))],
    sumBy c.lays fun l => sumBy [l.one, l.two] fun F => let R := (rolesT F.net []).val.filter fun r => decide (r.p ≤ r.q)
      (R.foldl (fun a r => a + ((F.kids.get r.id).val.map fun k => k.st.bad).getD 1000) 0, R.length),
    tally (dates.map fun t => decide (((kit (naive late)).pts c t).val = s.at_ t)) ]

def total (late : Bool) (n ev H Q seeds from_ : ℕ) : List Tally :=
  (List.range seeds).foldl (fun a k => let s := story n ev H Q (from_ + k)
    if s.q.pts = [] then a else List.zipWith Tally.add a (run late s)) (List.replicate 8 (0, 0))

end RangeLIS.Curve.Ind.Tall.Test
