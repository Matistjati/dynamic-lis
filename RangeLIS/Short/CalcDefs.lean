import RangeLIS.Short.ClaimsGroupDefs
import RangeLIS.Short.GroupLists
import RangeLIS.Curve.STreeDefs

/-!
# Short proof, thm:calc: the programs

**Paper:** `sec:calc-helper`, `thm:calc`, `lem:compress`.

| words of the text | here |
|---|---|
| "For a pair `(i,z)` at the last cut let `x^t = z`, and for `f = t, …, f_i + 1` let `x^{f-1}` be the present site of `(i,x^f)` in group `f`.  This is the *path*" | `Way`; `Way.at_ c`: the solved pair of the group `c + 1`, `Way.out c`: `x^c` |
| "We solve the middle one first and go on with the two halves, all blocks of a depth together" | `Gap`, `turnT`, `waysT` |
| "the interval (eq:bracket), where the end of the range is taken if a neighbour is missing or has no path at this cut.  At the last cut we take `{z}` instead" | `Mid.low`, `Mid.high` |
| "the helper of the starting legs gives `ΔF^{f_i}_i` on the interval by runs" | `enterT` (`linesT` is eq:runs) |
| "Then we go through the groups from west to east …: lem:group-intervals" | `fwdT` (the intervals at all cuts, the last one first) |
| "Then we go back from east to west: lem:group-points for the one pair `(i,x^f)`" | `backW` |
| "*Boxes.* … We solve the first and last corner of each ….  A box whose names do not all have the same first cut is flagged.  … As soon as a box is refused, it is flagged and goes no further" | `boxesT`: the state of a box is the constant, or `none` |
| "*Long lists*: lem:compress with `q = t`" | `thinScreen`; equal boxes are asked once (`packT`), so a list has at most `≲ n` members |
| "If `k = 0`, the change is `0`" | `calmScreen` |

The value of a point is read from the runs at the last cut, where the interval is `{z}`: this is `ΔF^t_i(z)` itself, and the desk is not needed for it.
The programs of the three group lemmas are parameters (`Trio`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open Steps
open RangeLIS.Curve (Screen Piece Box Pack Line Turn linesT batchT packT unpackT thinScreen calmScreen)
open Grp (zipT optT)

/-- The programs of lem:group-points, lem:group-boxes, lem:group-intervals. -/
structure Trio (τ : Type) where
  points : Station τ → List Quest → Steps (List Rep)
  boxes : Station τ → List Block → Steps (List (Option ℤ))
  intervals : Station τ → List Quest → Steps (List (List Piece))

/-- What does not change in one call: the station without its group, the parts, and a depth for all halvings. -/
structure Env (τ : Type) where
  T : Trio τ
  n : ℕ
  C : CalcData
  (d e : ℤ)
  K : Desk τ
  X : Parts
  k : ℕ
  dep : ℕ

variable {τ : Type} (E : Env τ)

/-- The station of the group `c + 1`. -/
def Env.station (c : ℕ) : Station τ := ⟨E.n, E.C, E.d, E.e, E.K, E.X.group (c + 1), c + 1, E.k⟩

/-- **A solved pair with its path**: the solved pairs of the groups `1 … t`. -/
structure Way where
  (i z : ℤ)
  reps : Array (Option Rep)

/-- The solved pair of the group `c + 1`; `none` if the source is not west of this group. -/
def Way.at_ (w : Way) (c : ℕ) : Option Rep := w.reps.getD c none
/-- The path at the cut `c`: `x^c`. -/
def Way.out (t : ℕ) (w : Way) (c : ℕ) : ℤ := if c = t then w.z else (w.at_ c).elim 0 Rep.x

/-- A pair between two solved ones. -/
structure Mid where
  (i z : ℤ)
  (lo up : Option Way)

namespace Mid
variable (m : Mid)
def loAt (c : ℕ) : Option Rep := m.lo.bind (Way.at_ · c)
def upAt (c : ℕ) : Option Rep := m.up.bind (Way.at_ · c)
/-- The interval at the cut `c` (eq:bracket). -/
def low (c : ℕ) : ℤ := if c = E.C.t then m.z else (m.loAt c).elim E.d Rep.x
def high (c : ℕ) : ℤ := if c = E.C.t then m.z else (m.upAt c).elim E.e Rep.x
end Mid

/-- The first cut of the name `i` is `c`. -/
def Env.enters (c : ℕ) (i : ℤ) : Bool := decide (E.C.fst c ≤ i) && (decide (c = 0) || decide (i < E.C.fst (c - 1)))

/-! ### Points -/

/-- The names that begin at the cut `c`: `ΔF^c_i` on the interval, by runs. -/
def enterT (c : ℕ) (ms : List Mid) : Steps (List (Option (List Piece))) := do
  let U ← mapL (fun m : Mid => if E.enters c m.i then some (⟨m.low E c, m.high E c, m.i⟩ : Line) else none) ms
  optT (linesT (E.X.enter c).diff.turn E.dep) U

/-- From the cut `c` to the cut `c + 1`. -/
def passT (c : ℕ) (ms : List Mid) (s : List (Option (List Piece))) : Steps (List (Option (List Piece))) := do
  let U ← zipT (fun (m : Mid) (o : Option (List Piece)) => o.map fun P => (⟨m.i, m.low E (c + 1), m.high E (c + 1), m.loAt c, m.upAt c, P⟩ : Quest)) ms s
  let V ← optT (E.T.intervals (E.station c)) U
  let N ← enterT E (c + 1) ms
  zipT (fun a b => a <|> b) V N

/-- From west to east; the states of the cuts `c, …, 0`. -/
def fwdT (ms : List Mid) : ℕ → Steps (List (List (Option (List Piece))))
  | 0 => do let s ← enterT E 0 ms; return [s]
  | c + 1 => do
    let S ← fwdT ms c
    let s ← passT E c ms (S.headD [])
    return s :: S

/-- One pair on the way back: the present end, and the path so far. -/
abbrev Tail := ℤ × List (Option Rep)

/-- One group on the way back. -/
def backS (c : ℕ) (ms : List Mid) (s : List (Option (List Piece))) (cur : List Tail) : Steps (List Tail) := do
  let P ← zipT Prod.mk ms cur
  let U ← zipT (fun (p : Mid × Tail) (o : Option (List Piece)) => o.map fun P => (⟨p.1.i, p.2.1, p.2.1, p.1.loAt c, p.1.upAt c, P⟩ : Quest)) P s
  let R ← optT (E.T.points (E.station c)) U
  zipT (fun (x : Tail) (r : Option Rep) => (r.elim x.1 Rep.x, r :: x.2)) cur R

/-- From east to west, through the groups `c, …, 1`; `S`: the states of the cuts `c - 1, …, 0`. -/
def backW (ms : List Mid) : ℕ → List (List (Option (List Piece))) → List Tail → Steps (List Tail)
  | 0, _, cur => do tick; return cur
  | c + 1, S, cur => do
    let cur ← backS E c ms (S.headD []) cur
    backW ms c S.tail cur

/-- The number on the single place of the interval at the last cut. -/
def valueOf (o : Option (List Piece)) : ℤ := match o with
  | some (p :: _) => p.2.2
  | _ => 0

/-- **All middle pairs of one depth**: their paths, and `ΔF^t_i(z)`. -/
def roundT (ms : List Mid) : Steps (List (Way × ℤ)) := do
  let S ← fwdT E ms E.C.t
  let cur ← mapL (fun m : Mid => ((m.z, []) : Tail)) ms
  let cur ← backW E ms E.C.t S.tail cur
  let W ← traverseL (fun x : Tail => toArrayL x.2) cur
  let W ← zipT (fun (m : Mid) A => (⟨m.i, m.z, A⟩ : Way)) ms W
  zipT (fun w o => (w, valueOf o)) W (S.headD [])

/-- The pairs between two solved ones. -/
structure Gap where
  (lo up : Option Way)
  pts : List (ℤ × ℤ)
  len : ℕ

/-- The middle pair and the two halves. -/
def cutG (g : Gap) : Steps (Option (Mid × List (ℤ × ℤ) × List (ℤ × ℤ))) := do
  let l ← takeL (g.len / 2) g.pts
  let r ← dropL (g.len / 2) g.pts
  match r with
  | [] => return none
  | x :: r => return some (⟨x.1, x.2, g.lo, g.up⟩, l, r)

def turnG (g : Gap) (c : Option (Mid × List (ℤ × ℤ) × List (ℤ × ℤ))) (a : Option (Way × ℤ)) : Turn Gap (List (Way × ℤ)) (Way × ℤ) := match c, a with
  | some (_, l, r), some w => .split ⟨g.lo, some w.1, l, g.len / 2⟩ ⟨some w.1, g.up, r, g.len - g.len / 2 - 1⟩ w
  | _, _ => .done []

/-- One depth. -/
def turnT (gs : List Gap) : Steps (List (Turn Gap (List (Way × ℤ)) (Way × ℤ))) := do
  let C ← traverseL cutG gs
  let M ← mapL (fun c : Option (Mid × List (ℤ × ℤ) × List (ℤ × ℤ)) => c.map Prod.fst) C
  let A ← optT (roundT E) M
  let P ← zipT Prod.mk gs C
  zipT (fun p a => turnG p.1 p.2 a) P A

/-- **All paths of an ordered list of pairs**, with `ΔF^t_i(z)`. -/
def waysT (ps : List (ℤ × ℤ)) : Steps (List (Way × ℤ)) := do
  let m ← lenL ps
  let A ← batchT (turnT E) (fun w b b' => appendL b (w :: b')) (E.dep + 3) [⟨none, none, ps, m⟩]
  return A.headD []

/-! ### Boxes -/

/-- A box with the paths of its two corners. -/
structure Item where
  B : Box
  (w₁ w₂ : Way)

/-- The box at the cut `c`: `[i₁,i₂] × [x^c_1, x^c_2]`. -/
def Item.at_ (q : Item) (c : ℕ) : Box := ⟨q.B.r₁, q.B.r₂, q.w₁.out E.C.t c, q.w₂.out E.C.t c⟩

/-- Boxes with their two paths. -/
def itemsT : List Box → List (Way × ℤ) → Steps (List Item)
  | b :: L, v :: w :: A => do tick; let r ← itemsT L A; return ⟨b, v.1, w.1⟩ :: r
  | _, _ => do tick; return []

def cornersT : List Box → Steps (List (ℤ × ℤ))
  | [] => do tick; return []
  | b :: L => do tick; let r ← cornersT L; return (b.r₁, b.c₁) :: (b.r₂, b.c₂) :: r

/-- The boxes whose names all begin at the cut `c`. -/
def openT (c : ℕ) (qs : List Item) : Steps (List (Option ℤ)) := do
  let U ← mapL (fun q : Item => if E.enters c q.B.r₁ && E.enters c q.B.r₂ then some (q.at_ E c) else none) qs
  let R ← optT (E.X.enter c).diff.test U
  mapL Option.join R

/-- From the cut `c` to the cut `c + 1`: a box that is refused goes no further. -/
def stepB (c : ℕ) (qs : List Item) (s : List (Option ℤ)) : Steps (List (Option ℤ)) := do
  let U ← zipT (fun (q : Item) (o : Option ℤ) => match o, q.w₁.at_ c, q.w₂.at_ c with
    | some ξ, some r, some r' => some (⟨q.at_ E (c + 1), r, r', ξ⟩ : Block)
    | _, _, _ => none) qs s
  let V ← optT (E.T.boxes (E.station c)) U
  let N ← openT E (c + 1) qs
  zipT (fun (a : Option (Option ℤ)) b => a.join <|> b) V N

/-- The constants at the cut `c`. -/
def constT (qs : List Item) : ℕ → Steps (List (Option ℤ))
  | 0 => openT E 0 qs
  | c + 1 => do
    let s ← constT qs c
    stepB E c qs s

def boxesT (bs : List Box) : Steps (List (Option ℤ)) := do
  let P ← cornersT bs
  let W ← waysT E P
  let Q ← itemsT bs W
  constT E Q E.C.t

/-! ### The screen -/

/-- **The slower helper**: `≲ t` for each member of the list.  Equal boxes are asked once.  Only points can be equal, and a point gets its value from its path: so no flag is counted twice. -/
def slowScreen : Screen where
  points L := do
    let B ← mapL (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) L
    let P ← packT B
    let Q ← mapL (fun x : Pack => (x.1.r₁, x.1.c₁)) P
    let W ← waysT E Q
    let A ← zipT (fun (x : Pack) (w : Way × ℤ) => (x, some w.2)) P W
    let A ← unpackT A
    mapL (fun o : Option ℤ => o.getD 0) A
  test L := do
    let P ← packT L
    let B ← mapL Prod.fst P
    let R ← boxesT E B
    let Q ← mapL (fun x : Pack => (x.1.r₁, x.1.c₁)) P
    let W ← waysT E Q
    let V ← zipT (fun (x : Pack) (w : Way × ℤ) => (x, w.2)) P W
    let A ← zipT (fun (x : Pack × ℤ) (o : Option ℤ) => (x.1, if x.1.1.isPoint then some x.2 else o)) V R
    unpackT A

/-- The number of binary digits of `n` (`0` for `n = 0`), one step for each halving. -/
def bitsT (n : ℕ) : Steps ℕ := do
  tick
  if n = 0 then return 0
  else
    let r ← bitsT (n / 2)
    return r + 1
termination_by n
decreasing_by omega

/-- The number for all halvings: `2 ^ dep > 64 n`. -/
def depT (n : ℕ) : Steps ℕ := do
  let e ← bitsT n
  return e + 6

/-- **Program of thm:calc**, from the programs of the three group lemmas. -/
def calcWith (T : Trio τ) (n : ℕ) (C : CalcData) (d e : ℤ) (K : Desk τ) (X : Parts) (k : ℕ) : Screen :=
  if k = 0 then calmScreen else
  let E := fun w : ℕ => (⟨T, n, C, d, e, K, X, k, w⟩ : Env τ)
  { points := fun L => do let w ← depT n; (thinScreen (slowScreen (E w)) w).points L
    test := fun L => do let w ← depT n; (thinScreen (slowScreen (E w)) w).test L }

end RangeLIS.Short.Calcul
