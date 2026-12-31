module

public import Tests.Lib.BelowNamesWrong
public import Tests.Lib.BelowPieceHard
public meta import Tests.Lib.BelowNamesWrong
public meta import Tests.Lib.BelowPieceHard

/-!
# Part 7, the names: long sequences of operations against brute force (used by `Tests/BelowNames.lean`, `Tests/BelowNamesLong.lean`)

`long` keeps some names of one piece and does edits of the points, shifts, and births of names in a random order. After each step every output of every name (value, first and last best
site) and the reported interval of changes is compared with `table`, a longest-chain table of its own. The worlds are made for the difficult cases:

* the edits of a phase come from a pool of at most six points around one place, so the same point goes and returns, often a mark; shifts are near it too, often of one or two sites;
* all words but one have the same rank, so one layer of a high term is different from the others (`BelowPieceBuilt.lean`);
* the weights have many equal neighbours, and in two of three worlds they begin below zero; some names have few sites.

An edit that would break the certificate is not done. `life`: edits in one life, then a new installation from the present points. The contract speaks of `life ≤ T`; a longer life is also right with
the naive indices as long as the certificate holds.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Cases

open Steps WaveLIS Store Sel

/-! ### `naive` with tables

The same answers as `naive`, also the same nonsense outside of the contracts and the same reports; but what is right is computed once for each version. -/

abbrev Grid := Array (Array ℤ)
abbrev QS := NS × Grid
abbrev QL := NL × Grid × Grid

def spread (l : List ℤ) (f : ℤ → ℤ) : Array ℤ := (l.map f).toArray

/-- Rows and columns are heights of the piece; an open window (`ofWin`) sticks out far. -/
def QS.of (q : Spot) (s : NS) : QS := (s, ((rng q.a q.b).map fun i => spread (rng q.a q.b) fun j => if i ≤ j then dist s.1 (q.x₀, i) (q.x₁, j) else 0).toArray)

def QL.of (q : Spot) (s : NL) : QL :=
  (s, (s.2.1.map fun p => spread (rng q.a p.2) fun i => dist s.1 (q.x₀, i) p).toArray, (s.2.1.map fun p => spread (rng p.2 q.b) fun j => dist s.1 p (q.x₁, j)).toArray)

def quick : Inner QS QL where
  shorts q :=
    { build := fun w ps => do let s ← (naive.shorts q).build w ps; return QS.of q s
      read := fun s i j => if (s.1.2.1 ≤ i ∧ q.a ≤ i) ∧ i ≤ j ∧ j ≤ s.1.2.2 ∧ j ≤ q.b then return (s.2.getD (i - q.a).toNat #[]).getD (j - q.a).toNat 0 else (naive.shorts q).read s.1 i j
      event := fun s z up => do let r ← (naive.shorts q).event s.1 z up; return (QS.of q r.1, QS.of q r.2.1, r.2.2) }
  legs q :=
    { build := fun w ps ms => do let s ← (naive.legs q).build w ps ms; return QL.of q s
      readF := fun s t i =>
        if (s.1.2.2.1 ≤ i ∧ q.a ≤ i) ∧ i ≤ (s.1.2.1.getD t (0, 0)).2 ∧ t < s.1.2.1.length then return (s.2.1.getD t #[]).getD (i - q.a).toNat 0 else (naive.legs q).readF s.1 t i
      readB := fun s t j =>
        let y := (s.1.2.1.getD t (0, 0)).2
        if (j ≤ s.1.2.2.2 ∧ j ≤ q.b) ∧ y ≤ j ∧ t < s.1.2.1.length then return (s.2.2.getD t #[]).getD (j - y).toNat 0 else (naive.legs q).readB s.1 t j
      event := fun s z up => do let r ← (naive.legs q).event s.1 z up; return (QL.of q r.1, QL.of q r.2.1, r.2.2) }

abbrev Ops := PieceOps (Inst QS QL) (Geo QS QL) (Ticket QS QL) Name

/-! ### Brute force -/

/-- `H(t, j)` for all heights `0 ≤ t, j ≤ b`: for each `t` one pass over the columns, `best[j]` is the longest chain so far with heights in `(t, j]`. -/
def table (b : ℕ) (Z : List Point) : Array (Array ℤ) :=
  (Array.range (b + 1)).map fun t => Z.foldl (fun best p =>
    if p.2.toNat ≤ t then best else
      let y := p.2.toNat
      let c := best.getD (y - 1) 0 + 1
      best.mapIdx fun j x => if y ≤ j then max x c else x) (Array.replicate (b + 1) 0)

/-- The right answer for the terminal `j`: the greatest offer, the first and the last site that make it. -/
def best (H : Array (Array ℤ)) (β : Tab) (lo j : ℕ) : ℤ × ℤ × ℤ :=
  let l := (List.range (j + 1 - lo)).map fun k => (β.getD (lo + k) 0 + (H.getD (lo + k) #[]).getD j 0, ((lo + k : ℕ) : ℤ))
  let m := l.foldl (fun m x => max m x.1) ((l.head?.map Prod.fst).getD 0)
  let w := (l.filter fun x => x.1 == m).map Prod.snd
  (m, w.head?.getD 0, w.getLast?.getD 0)

/-- One name: number, first site, present weights, state. -/
structure Live where
  i : ℕ
  lo : ℕ
  β : Tab
  v : Name

structure Dice where
  s : ℕ

def Dice.roll (d : Dice) (k : ℕ) : ℕ × Dice := let s := next d.s; (die s k, ⟨s⟩)

/-- Points near the diagonal; weights with equal neighbours that may begin below zero; one odd word. -/
def close (cols N T B d seed : ℕ) : World := Id.run do
  let w := world cols N T B 0 seed 1
  let mut D : Dice := ⟨seed * 104729 + 3⟩
  let (k, D') := D.roll 3
  let (c, D'') := D'.roll 12
  D := D''
  let F := w.F.map fun β => β.map fun x => x - (if k = 0 then 0 else (c : ℤ) + 4)
  let mut lo := w.lo
  let (n, D') := D.roll 3
  D := D'
  if n = 0 then lo := lo.set! (N - 1) ((cols : ℤ) - 1)
  let mut q := w.q
  for _ in [0:30] do
    let (a, D₁) := D.roll 1000
    let (b, D₂) := D₁.roll 1000
    let (at', D₃) := D₂.roll d
    D := D₃
    q := { q with ws := (List.range d).map fun i => if i = at' then b else a }
    if covered q (partOf q w.Z) w.Z then break
  return { w with q := q, lo := lo, F := F }

/-- The marks of all layers of the high terms. -/
def marksOf (s : Inst QS QL) : List Point :=
  s.p.entries.flatMap fun e => match (s.birth.get e.id).val with
    | some (.high Ls, _) => Ls.toList.flatMap fun L => match L with | some L => L.ps.toList | none => []
    | _ => []

/-- `none`: all right. Else the step and what was wrong. -/
structure Report where
  c : Count
  steps : ℕ
  bad : Option (ℕ × String)

variable (O : Ops)

/-- All outputs of a name. -/
def rightAt (q : Spot) (I : Ink) (s : Inst QS QL) (g : Geo QS QL) (H : Array (Array ℤ)) (x : Live) : Bool :=
  (List.range (q.b.toNat + 1 - x.lo)).all fun k => (O.ask q I s g x.v ((x.lo + k : ℕ) : ℤ)).val == best H x.β x.lo (x.lo + k)

/-- The reported interval, between two tables and two vectors. -/
def saysRight (q : Spot) (up : Bool) (J : ℤ × ℤ) (H H' : Array (Array ℤ)) (β β' : Tab) (lo : ℕ) : Bool :=
  (decide (J.2 < J.1) || decide ((lo : ℤ) ≤ J.1 ∧ J.2 ≤ q.b)) && (List.range (q.b.toNat + 1 - lo)).all fun k =>
    (best H' β' lo (lo + k)).1 == (best H β lo (lo + k)).1 + if J.1 ≤ ((lo + k : ℕ) : ℤ) ∧ ((lo + k : ℕ) : ℤ) ≤ J.2 then sign up else 0

/-- What happened to a name in a step. -/
def seen (q : Spot) (s : Inst QS QL) (H₀ H : Array (Array ℤ)) (F : Tab) (x : Live) : List String :=
  let js := (List.range (q.b.toNat + 1 - x.lo)).map (x.lo + ·)
  (if js.any fun j => best H x.β x.lo j != best H₀ F x.lo j then ["state: outputs differ from the fresh name"] else []) ++
  (if s.p.entries.any fun e => (x.v.t.get e.id).val.isSome then ["state: a term of its own"] else []) ++
  (if s.p.entries.any fun e => e.term.kind = .high ∧ (x.v.t.get e.id).val.isSome then ["state: a high term of its own"] else []) ++
  (if js.any fun j => let o := best H x.β x.lo j; o.2.1 < o.2.2 then ["state: ties between sites"] else []) ++
  (if x.β.getD x.lo 0 < 0 then ["state: first weight below zero"] else []) ++
  (if js.length ≤ 2 then ["state: at most two sites"] else [])

end RangeLIS.BelowHalf.Piece.Cases
