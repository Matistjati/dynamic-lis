import Tests.Curve.OTest
import RangeLIS.Curve.OLifeDefs
import RangeLIS.Curve.PWalker

/-!
# O2 and O4: the divider with desks and the screens inside a life, against brute force (tests, no theorem)

**Paper:** `lem:divider`, `lem:low-life`.

Five dates `0 … 4` of one array, with random events between them; openings at the dates `0`, `2`, `3`.  The desks of both rows are **exact tables** computed from the points (not the services of real groups), the raw tests ask by brute force whether the difference of the raw group is flat on both date boxes; `path` is `walkT` of P4 with `lowCrew`, and `old` is the store `exit` of the opening.
Compared: `dividerT` with all runs of `q_t - q_u`; `lowScreenT` between the dates `1` and `2` of the first period and `0`, `1`, by values at ordered pairs, by constants on ordered boxes, and by the number of flags, at most `22 k`; `lowPointsT` with the lengths at the date; `lifeScreen` from the date `1` to the date `4`.
Planted errors, each must be found: `1` both paths with the inputs of the first date; `2` no test of the entrance rectangles; `3` the divider without its last group.
Not tested: prices, `attachT`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low.OTest

open Steps
open RangeLIS.Curve.Pass (Desk Hit Probe walkT)

abbrev Tab := Array (Array (Array ℤ))

def tab (n r c : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : Tab := (Array.range n).map fun k => (Array.range r).map fun i => (Array.range c).map fun j => f k i j

def Tab.at (T : Tab) (k : ℕ) (i j : ℤ) : ℤ := (((T[k]?.getD #[])[i.toNat]?).getD #[])[j.toNat]?.getD (-9999)

/-- The value and the least place of a maximum. -/
def top (l h : ℤ) (f : ℤ → ℤ) : ℤ × ℤ := let r := best l h f; (r.1, r.2.1)

def pieces (f : ℤ → ℤ) (l h : ℤ) : List Piece := (mergeT ((range l h).map fun x => ((x, x, f x) : Piece))).val

/-- The exact services of one group: `F`, `F'` the families at its two cuts at the opening, `M` the group at the date; sites `d₀ … `. -/
def desk (d₀ : ℤ) (F F' M : ℤ → ℤ → ℤ) : Desk Unit where
  points L := ⟨L.map fun p => hit (top (max p.x₀ d₀) (min p.x₁ p.j) fun x => F p.i x + corr p.runs x + M x p.j), L.length + 1⟩
  frozen L := ⟨L.map fun x => hit (ice x.1 x.2), L.length + 1⟩
  before i j := return F' i j
  screen := ⟨fun L => ⟨L.map fun x => (ice x.1 x.2).1 - F' x.1 x.2, L.length + 1⟩,
    fun L => ⟨L.map fun b => match pieces (fun j => (ice b.r₁ j).1 - F' b.r₁ j) b.c₁ b.c₂ with
      | [p] => if (range b.r₁ b.r₂).all fun i => (range b.c₁ b.c₂).all fun j => (ice i j).1 - F' i j = p.2.2 then some p.2.2 else none
      | _ => none, L.length + 1⟩⟩
where
  hit (v : ℤ × ℤ) : Hit Unit := ⟨v.1, v.2, ()⟩
  ice (i j : ℤ) : ℤ × ℤ := top d₀ j fun x => F i x + M x j
  corr (P : List Piece) (x : ℤ) : ℤ := (P.find? fun p => p.1 ≤ x && x ≤ p.2.1).elim (-1000) (·.2.2)

/-- What is known of one date: `q`, the lengths, the family and the groups of the forward row, the profile and the groups of the turned row. -/
structure Date where
  P : List P2
  q : ℤ → ℤ
  T : ℤ → ℤ → ℤ
  F : ℕ → ℤ → ℤ → ℤ
  M : ℕ → ℤ → ℤ → ℤ
  B : ℕ → ℤ → ℤ → ℤ
  N : ℕ → ℤ → ℤ → ℤ

def date (P : List P2) (X g : ℕ) (a μ b : ℤ) : Date :=
  let cut := fun k : ℕ => ((k * X / g : ℕ) : ℤ)
  let cut' := fun k : ℕ => -cut (g - k)
  let back := P.reverse.map fun p => ((1 - p.1, μ + 1 - p.2) : P2)
  let q := fun x => lis P 0 X (min x μ) μ
  let r := (μ - a).toNat + 1
  let s := (b - a).toNat + 1
  let tT := tab 1 r s fun _ i j => lis P 0 X (a + i) (a + j)
  let tF := tab (g + 1) r s fun k i x => (best a (a + x) fun z => min 0 (q (a + i) - q z) + lis P 0 (cut k) z (a + x)).1
  let tM := tab g s s fun k x j => lis P (cut k) (cut (k + 1)) (a + x) (a + j)
  let tB := tab (g + 1) 1 r fun k _ x => lis back (-(X : ℤ)) (cut' k) 0 x
  let tN := tab g r r fun k x j => lis back (cut' k) (cut' (k + 1)) x j
  ⟨P, q, fun i j => tT.at 0 (i - a) (j - a), fun k i x => tF.at k (i - a) (x - a), fun k x j => tM.at k (x - a) (j - a), fun k i x => tB.at k i x, fun k x j => tN.at k x j⟩

/-- Events: a point leaves, or a free slot gets a free height. -/
def change (P : List P2) (X H : ℕ) (a b : ℤ) : ℕ → UInt64 → ℕ → List P2 × UInt64 × ℕ
  | 0, r, k => (P, r, k)
  | m + 1, r, k =>
    let r := next r
    let s : ℤ := rnd r X + 1
    let r := next r
    let h : ℤ := rnd r H + 1
    let inside := fun h : ℤ => if a < h && h ≤ b then 1 else 0
    match P.find? fun p => p.1 = s with
    | some p => change (P.erase p) X H a b m r (k + inside p.2)
    | none => if P.any fun p => p.2 = h then change P X H a b m r k else change ((P.filter fun p => p.1 < s) ++ (s, h) :: P.filter fun p => s < p.1) X H a b m r (k + inside h)

/-- `lowScreenT` with a place for the error `2`. -/
def lowScreenE (mode d g e e' : ℕ) (a μ b : ℤ) (back : Bool → List (Desk Unit)) (path : (Bool → Screen) → Bool → List (ℤ × ℤ) → Steps (List (List ℤ × List Unit × ℤ))) (raw : ℕ → List (Case Unit) → Steps (List Bool)) : Steps Screen :=
  if mode ≠ 2 then lowScreenT d g e e' a μ b back path raw
  else do
    let A ← dividerT d a μ (back false)
    let A' ← dividerT d a μ (back true)
    let Q₀ ← inputT a μ b [(a, μ, 0)] A
    let Q₁ ← inputT a μ b [(a, μ, 0)] A'
    let W := lowWalker a (path fun s => if s then Q₁ else Q₀) Q₀ raw
    return thinScreen (prodScreen { W with test := fun k => match k with | 0 => mapL fun _ => true | k + 1 => raw k } (g + 1) e) e'

/-- The screen between the dates `s`, `t` of the period with the opening `u`. -/
def lowScreen (mode : ℕ) (X g : ℕ) (a μ b : ℤ) (r : UInt64) (u s t : Date) : Screen :=
  let D := fun z : Bool => if z then t else s
  let cuts := (List.range (g + 1)).map fun k => ((k * X / g : ℕ) : ℤ)
  let back := u.P.reverse.map fun p => ((1 - p.1, μ + 1 - p.2) : P2)
  let O := (openT a μ b ((rows back (next r) (cuts.reverse.map fun c => -c) 0 (μ - a)).map block) ((rows u.P r cuts a b).map block)).val
  let d := Nat.clog 2 ((b - a).toNat + 1)
  let h := Nat.clog 2 ((μ + b - 2 * a).toNat + 2)
  let route := fun z : Bool => (List.range (if mode = 3 then g - 1 else g)).map fun k => desk 0 (u.B k) (u.B (k + 1)) ((D z).N k)
  let fore := fun z : Bool => fun k => desk a (u.F k) (u.F (k + 1)) ((D z).M k)
  let path := fun (Q : Bool → Screen) => walkT (fun z => lowCrew a b (if mode = 1 then Q false else Q z) d (fore z)) (fun _ => return a) (fun _ => famReadT O.exit) g d h
  let raw := fun (k : ℕ) (L : List (Case Unit)) => (⟨L.map fun x => [false, true].all fun z => flat (fun x j => t.M k x j - s.M k x j) (x.box z), L.length + 1⟩ : Steps (List Bool))
  (lowScreenE mode d g (Nat.clog 2 ((μ - a).toNat + 1)) (Nat.clog 2 (4 * (b - a).toNat + 1)) a μ b route path raw).val
where
  flat (f : ℤ → ℤ → ℤ) (B : Box) : Bool :=
    let V := (range B.r₁ B.r₂).flatMap fun x => ((range B.c₁ B.c₂).filter fun j => x ≤ j).map fun j => f x j
    V.all fun v => v = V.headD 0

structure Tally where
  bad : ℕ := 0
  runs : ℕ := 0
  values : ℕ := 0
  moved : ℕ := 0
  const : ℕ := 0
  flat : ℕ := 0
  none : ℕ := 0
  events : ℕ := 0
  excess : ℕ := 0
deriving Repr

/-- An ordered chain of numbers in `l … h`. -/
def chain (l h : ℤ) (m : ℕ) (r : UInt64) : List ℤ := ((List.range m).map fun i => l + rnd (next (r + UInt64.ofNat (i * 977 + 13))) ((h - l).toNat + 1)).toArray.qsort (· < ·) |>.toList

/-- A screen `Q` for `D` on `a … μ` × `μ … b`, with `k` events: values, constants, flags. -/
def judge (S : Tally) (Q : Screen) (D : ℤ → ℤ → ℤ) (a μ b : ℤ) (k m : ℕ) (r : UInt64) : Tally := Id.run do
  let mut S := S
  let I := chain a μ (2 * m) r
  let J := chain μ b (2 * m) (next r)
  let Z := I.zip J
  let V := (Q.points Z).val
  if V.length ≠ Z.length then S := { S with bad := S.bad + 1000 }
  for (z, v) in Z.zip V do
    S := { S with values := S.values + 1, moved := S.moved + (if D z.1 z.2 ≠ 0 then 1 else 0), bad := S.bad + (if v ≠ D z.1 z.2 then 1 else 0) }
  let Bs : List Box := (List.range m).map fun t => ⟨I[2 * t]!, I[2 * t + 1]!, J[2 * t]!, J[2 * t + 1]!⟩
  let T := (Q.test Bs).val
  if T.length ≠ m then S := { S with bad := S.bad + 1000 }
  if T.countP Option.isNone > 22 * k then S := { S with excess := S.excess + 1 }
  for (B, o) in Bs.zip T do
    let all := fun c => (range B.r₁ B.r₂).all fun i => (range B.c₁ B.c₂).all fun j => D i j = c
    match o with
    | none => S := { S with none := S.none + 1, flat := S.flat + (if all (D B.r₁ B.c₁) then 1 else 0) }
    | some c => S := { S with const := S.const + (if c ≠ 0 then 1 else 0), bad := S.bad + (if all c then 0 else 1) }
  return S

def life (mode : ℕ) (S : Tally) (r : UInt64) (X H g ev : ℕ) : Tally := Id.run do
  let mut S := S
  let a : ℤ := rnd (next r) (H / 3)
  let μ := a + 1 + rnd (next (next r)) (H / 2)
  let b := μ + rnd (next (next (next r))) (H + 1 - μ.toNat)
  let P₀ := points r X H
  let (P₁, r₁, k₁) := change P₀ X H a b ev (next r) 0
  let (P₂, r₂, k₂) := change P₁ X H a b ev r₁ 0
  let (P₃, r₃, k₃) := change P₂ X H a b ev r₂ 0
  let (P₄, _, k₄) := change P₃ X H a b ev r₃ 0
  let D := [P₀, P₁, P₂, P₃, P₄].map fun P => date P X g a μ b
  match D with
  | [D₀, D₁, D₂, D₃, D₄] =>
    -- O2
    let d := Nat.clog 2 ((μ - a).toNat + 1)
    for (t, k) in [(D₁, k₁), (D₂, k₁ + k₂)] do
      let R := (dividerT d a μ ((List.range (if mode = 3 then g - 1 else g)).map fun k => desk 0 (D₀.B k) (D₀.B (k + 1)) (t.N k))).val
      S := { S with runs := S.runs + (if R.length > 1 then 1 else 0), bad := S.bad + (if R = pieces (fun x => t.q x - D₀.q x) a μ && R.length ≤ 2 * k + 1 then 0 else 1) }
    -- O4, one period
    let Q₁₂ := lowScreen mode X g a μ b r D₀ D₁ D₂
    let Q₀₁ := lowScreen mode X g a μ b r D₀ D₀ D₁
    S := { S with events := S.events + k₁ + k₂ + k₃ + k₄ }
    S := judge S Q₁₂ (fun i j => D₂.T i j - D₁.T i j) a μ b k₂ 5 r₁
    S := judge S Q₀₁ (fun i j => D₁.T i j - D₀.T i j) a μ b k₁ 12 r₂
    -- the values at the date 1
    let Z := (chain a μ 6 r₂).zip (chain μ b 6 r₃)
    let V := (lowPointsT (fun i j => return D₀.T i j) Q₀₁ Z).val
    S := { S with bad := S.bad + (if V = Z.map fun z => D₁.T z.1 z.2 then 0 else 1) }
    -- any two dates
    let full := fun D : Date => (range a μ).flatMap fun i => (range μ b).map fun j => ((⟨i, i, j, j⟩, D.T i j) : Rect)
    let I := (periodT a μ b (full D₂) (full D₃)).val
    let Q₃₄ := lowScreen mode X g a μ b r₃ D₃ D₃ D₄
    let L := lifeScreen Q₁₂ [I] Q₃₄
    S := judge S L (fun i j => D₄.T i j - D₁.T i j) a μ b 1000 5 r₃
  | _ => S := { S with bad := S.bad + 1 }
  return S

def lives (mode n X H g ev : ℕ) : Tally := (List.range n).foldl (fun S t => life mode S (next (next (UInt64.ofNat (7919 * t + X + 31 * H + g)))) X H g ev) {}

#eval lives 0 25 6 7 2 1
#eval lives 0 15 8 8 3 2
#eval lives 0 8 10 10 3 4
#eval lives 0 10 8 8 1 2
-- planted errors
#eval lives 1 15 8 8 3 2
#eval lives 2 15 8 8 3 2
#eval lives 3 15 8 8 3 2

end RangeLIS.Curve.Low.OTest
