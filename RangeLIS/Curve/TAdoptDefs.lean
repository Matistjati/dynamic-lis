import RangeLIS.Curve.TRawDefs

/-!
# T2, across the adoptions of a fixed high cell: the programs (definitions only)

**Paper:** `lem:adoptions`, `lem:edges`.

Source: T2 "Across adoptions of a fixed high cell".  Statements: `TAdoptStatements.lean`.

| text | here |
|---|---|
| "The two leg references of each layer are adopted at common dates including birth"; "For each completed interval of `c>0` events … store the R1 indices"; "At a given date find the actual entries"; "For any two dates there screen the difference" | `Adopted`: `index`, `now`, `near` |
| "Read the one or two directories of adoption dates by search." | `find`, `date` |
| (10): "use R1 and its list tree on the completed intervals, and the assumed operations on at most two partial intervals" | `Adopted.testT`; `Adopted.screen`, for two dates in any order `Adopted.between` |
| "For a point list use the point operation in its own partial interval." | `Adopted.pointsT` |
| "at an adoption `v` store a tree on `p` for the maximum of `A_v(x_*,p)+C_v(p,j)`" | `Edge`, `edgeTreeT` |
| "Compute the two entire output differences from `v` by R3.  In detail … Get its runs … Store the difference on stripes by R1.  Combine its tests with those of `C_s-C_v`." | `Edge.fromT` |
| "Subtract the two returned lists." "on an empty layer, vote zero" | `minusT`, `Edge.lineT` |
| "Sort all breakpoints, take a majority on each common run and coalesce." | `voteT`, `edgeT` |
| "For a fixed terminal reverse the orders of pivots and starts and use the transpose of the first leg." | `Screen.back`, `backR` |

**Differences against the text.**  (1) The tree on `p` is the shared selector of paper 2 with the terminals as its inputs and one argument only ("One can exchange the roles of the input and column parameters"), so that nothing is paid for the variation of `C_v`; its private shifts are those of R2 (`lineSolver`).
(2) The runs of the weight change come from R3 itself, for a problem with one row (`oneRow`): the maximum over one row is the row.  (3) The breakpoints are not sorted, all lists are walked together.  (4) On a prefix without a feasible pivot the layer may vote anything; it misses the pair in any case.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Sel (Src Frame Tree)

/-! ### Any two dates -/

/-- One leg of one layer through its adoptions `0, 1, …`.  `find s`: the number of the last adoption at or before `s`; `date i`: its date; `index i`: the stored R1 index of the completed interval from the adoption `i` to `i+1`; `now s`: "the actual entries" at a date; `near u t`: the screen between two dates of one interval. -/
structure Adopted where
  find : ℕ → Steps ℕ
  date : ℕ → Steps ℕ
  index : ℕ → BoxTest
  now : ℕ → List (ℤ × ℤ) → Steps (List ℤ)
  near : ℕ → ℕ → List Box → Steps (List (Option ℤ))

/-- The sum of two lists of constants; a flag stays. -/
def plusT : List (Option ℤ) → List (Option ℤ) → Steps (List (Option ℤ))
  | a :: L, b :: R => do
    tick
    let r ← plusT L R
    return (match a, b with | some x, some y => some (x + y) | _, _ => none) :: r
  | _, _ => do tick; return []

/-- The stored tests `i, i+1, …`, `k` of them. -/
def Adopted.testsT (E : Adopted) : ℕ → ℕ → Steps (List BoxTest)
  | 0, _ => do tick; return []
  | k + 1, i => do
    tick
    let r ← E.testsT k (i + 1)
    return E.index i :: r

/-- **(10), boxes**, for `u ≤ t`. -/
def Adopted.testT (E : Adopted) (u t : ℕ) (L : List Box) : Steps (List (Option ℤ)) := do
  let i ← E.find u
  let j ← E.find t
  if j ≤ i then E.near u t L
  else do
    let v ← E.date (i + 1)
    let w ← E.date j
    let a ← E.near u v L
    let ts ← E.testsT (j - (i + 1)) (i + 1)
    let b ← (sumScreen ts).test L
    let c ← E.near w t L
    let r ← plusT a b
    plusT r c

/-- Member by member the first minus the second. -/
def lessT : List ℤ → List ℤ → Steps (List ℤ)
  | a :: L, b :: R => do
    tick
    let r ← lessT L R
    return (a - b) :: r
  | _, _ => do tick; return []

def Adopted.pointsT (E : Adopted) (u t : ℕ) (L : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let b ← E.now t L
  let a ← E.now u L
  lessT b a

/-- **The change from the date `u` to the date `t`**, `u ≤ t`. -/
def Adopted.screen (E : Adopted) (u t : ℕ) : Screen := ⟨E.pointsT u t, E.testT u t⟩

/-- The negative of a difference. -/
def Screen.neg (Q : Screen) : Screen where
  points L := do let r ← Q.points L; mapL (fun x => -x) r
  test L := do let r ← Q.test L; mapL (Option.map fun x => -x) r

/-- The change from the date `v` to the date `s`, in any order. -/
def Adopted.between (E : Adopted) (v s : ℕ) : Screen := if v ≤ s then E.screen v s else (E.screen s v).neg

/-! ### One layer from a fixed end -/

/-- **One layer for a fixed end** (`x_*`, or `j_*` after turning): the eligible pivots `r₀ … r₁`, the row `o` of the weights, the free coordinate `c₀ … c₁`.  `find u`: the date of the latest adoption `v ≤ u`; for an adoption date `v` the stored `tree v`, the readers of the weights `w v` and of the matrix `m v`; `dw v s`, `dm v s`: the screens of both changes from `v` to `s`. -/
structure Edge where
  o : ℤ
  r₀ : ℤ
  r₁ : ℤ
  c₀ : ℤ
  c₁ : ℤ
  d : ℕ
  find : ℕ → Steps ℕ
  tree : ℕ → Steps Tree
  w : ℕ → ℤ → Steps ℤ
  m : ℕ → Entry
  dw : ℕ → ℕ → Screen
  dm : ℕ → ℕ → Screen

/-- The readers of the tree: inputs `j`, sites `p`, one argument. -/
def edgeSrc (r₀ : ℤ) (w : ℤ → Steps ℤ) (m : Entry) : Src := ⟨fun j p => m p j, fun _ => return r₀, fun p _ => w p, fun _ => return 0⟩

/-- **What is stored at an adoption.** -/
def edgeTreeT (r₀ r₁ c₀ c₁ : ℤ) (w : ℤ → Steps ℤ) (m : Entry) : Steps Tree := do
  let es ← countT (r₁ - r₀).toNat (r₀ + 1)
  Tree.build (edgeSrc r₀ w m) ⟨c₀, c₁, r₀, r₁, 0⟩ es

/-- The restricted oracle of the tree: the first and the last winner on an interval of pivots. -/
def edgePick (r₀ r₁ c₀ c₁ : ℤ) (w : ℤ → Steps ℤ) (m : Entry) (T : Tree) : Pick := fun _ j s t => do
  let r ← T.read (edgeSrc r₀ w m) ⟨c₀, c₁, r₀, r₁, 0⟩ j 0 s t
  match r with
  | none => return (s, s)
  | some v => return v.2

/-- The problem with one row `o` and the matrix zero; the version is the weight of the row. -/
def oneRow (o : ℤ) : Solver ℤ where
  ask s _ := return (s, o, o)
  shift s up v v' := return if v ≤ o ∧ o ≤ v' then (if up then s + 1 else s - 1) else s

/-- **All runs of the change of the maximum from the adoption date `v` to `s`.** -/
def Edge.fromT (E : Edge) (v s : ℕ) : Steps (List Piece) := do
  let g ← runsT (oneRow E.o) (E.dw v s) ⟨E.o, E.o, E.r₀, E.r₁, E.d⟩ 0
  let W₀ ← Stripe.zeroT E.r₀ E.r₁
  let W ← W₀.addAllT 1 g
  let st ← lineStart E.r₀ E.r₁
  let T ← E.tree v
  runsT (lineSolver (edgePick E.r₀ E.r₁ E.c₀ E.c₁ (E.w v) (E.m v) T) ⟨0, 0, E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ (fun _ p => E.w v p) (E.m v) .nil 0 E.r₀ E.r₁ E.c₀ E.c₁)
    ((E.dm v s).plusRows W) ⟨E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ st

/-- What is left of a list of pieces after the place `e`. -/
def restT (e : ℤ) : List Piece → List Piece
  | [] => []
  | p :: P => if p.2.1 ≤ e then P else (e + 1, p.2.1, p.2.2) :: P

/-- The first function minus the second; both on the same interval. -/
def minusT : List Piece → List Piece → Steps (List Piece)
  | p :: P, q :: R => do
    tick
    let e := min p.2.1 q.2.1
    let r ← minusT (restT e (p :: P)) (restT e (q :: R))
    return (p.1, e, p.2.2 - q.2.2) :: r
  | _, _ => do tick; return []
termination_by P R => P.length + R.length
decreasing_by
  simp only [restT, List.length_cons]
  rcases le_total p.2.1 q.2.1 with h | h
  · rw [min_eq_left h, if_pos le_rfl]; split_ifs <;> (try simp only [List.length_cons]) <;> omega
  · rw [min_eq_right h, if_pos (le_refl q.2.1)]; split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- **The vote of one layer** for the change of the line from `u` to `t`. -/
def Edge.lineT (E : Edge) (u t : ℕ) : Steps (List Piece) := do
  tick
  if E.r₀ ≤ E.r₁ then
    let v ← E.find u
    let g ← E.fromT v t
    let h ← E.fromT v u
    minusT g h
  else return [(E.c₀, E.c₁, 0)]

/-! ### The vote of the layers -/

/-- The value of more than half of a list, if there is one: `c` is the candidate, `k` its lead. -/
def majorT : List ℤ → ℤ → ℕ → Steps ℤ
  | [], c, _ => do tick; return c
  | x :: L, c, k => do
    tick
    if k = 0 then majorT L x 1 else if x = c then majorT L c (k + 1) else majorT L c (k - 1)

/-- The least end of the first pieces, and their values. -/
def headsT : ℤ → List (List Piece) → Steps (ℤ × List ℤ)
  | e, [] => do tick; return (e, [])
  | e, [] :: L => do tick; headsT e L
  | e, (p :: _) :: L => do
    tick
    let r ← headsT (min e p.2.1) L
    return (r.1, p.2.2 :: r.2)

/-- All functions from `e + 1` on. -/
def cutT (e : ℤ) (L : List (List Piece)) : Steps (List (List Piece)) :=
  mapL (restT e) L

/-- The common runs from `a` on, with the majority of the values; `n`: enough steps. -/
def voteT (c₁ : ℤ) : ℕ → ℤ → List (List Piece) → Steps (List Piece)
  | 0, _, _ => do tick; return []
  | n + 1, a, L => do
    tick
    if c₁ < a then return []
    else do
      let h ← headsT c₁ L
      let v ← majorT h.2 0 0
      let L' ← cutT h.1 L
      let r ← voteT c₁ n (h.1 + 1) L'
      return (a, h.1, v) :: r

/-- The number of all pieces. -/
def totalT : List (List Piece) → Steps ℕ
  | [] => do tick; return 0
  | P :: L => do
    tick
    let n ← lenL P
    let r ← totalT L
    return n + r

/-- **The change of the true line from `u` to `t`**, from all layers. -/
def edgeT (c₀ c₁ : ℤ) (Es : List Edge) (u t : ℕ) : Steps (List Piece) := do
  let L ← traverseL (fun E : Edge => E.lineT u t) Es
  let n ← totalT L
  let r ← voteT c₁ (n + 1) c₀ L
  mergeT r

/-! ### Turning -/

/-- The same difference with both orders reversed and rows and columns exchanged: `D' p x = D (-x) (-p)`. -/
def Screen.back (Q : Screen) : Screen where
  points L := do
    let L' ← revT L []
    let M ← mapL (fun x : ℤ × ℤ => (-x.2, -x.1)) L'
    let r ← Q.points M
    revT r []
  test L := do
    let L' ← revT L []
    let M ← mapL (fun b : Box => (⟨-b.c₂, -b.c₁, -b.r₂, -b.r₁⟩ : Box)) L'
    let r ← Q.test M
    revT r []

/-- A list of runs with the order reversed. -/
def backR (L : List Piece) : Steps (List Piece) := do
  let r ← revT L []
  mapL (fun p : Piece => (-p.2.1, -p.1, p.2.2)) r

/-! ### The four lines of a high cell -/

/-- One layer of a high cell through its life: pivots `p₀ … p₁`, `2 ^ d` more than the number of all indices, both legs with their adoptions at common dates, the readers of both extended legs at the adoption dates, and for the four ends (`false`, `false`: `min X`; `false`, `true`: `max X`; `true`, …: `min Z`, `max Z`) the first or last eligible pivot and the stored trees. -/
structure StandLayer where
  p₀ : ℤ
  p₁ : ℤ
  d : ℕ
  A : Adopted
  C : Adopted
  rA : ℕ → Entry
  rC : ℕ → Entry
  end_ : Bool → Bool → ℤ
  tree : Bool → Bool → ℕ → Steps Tree
  /-- the number of the layer in its cell; no program of T2 reads it -/
  id : ℕ := 0

/-- The fixed starts and terminals. -/
def ends (z : Box) (a s : Bool) : ℤ := if a then (if s then z.c₂ else z.c₁) else if s then z.r₂ else z.r₁

/-- The date of the latest adoption. -/
def StandLayer.lastT (l : StandLayer) (u : ℕ) : Steps ℕ := do
  let i ← l.A.find u
  l.A.date i

/-- The layer from a fixed start `x_*`: the pivots from the first eligible one on. -/
def StandLayer.fromStart (l : StandLayer) (z : Box) (s : Bool) : Edge :=
  ⟨ends z false s, l.end_ false s, l.p₁, z.c₁, z.c₂, l.d, l.lastT, l.tree false s, fun v p => l.rA v (ends z false s) p, l.rC, l.A.screen, l.C.screen⟩

/-- The layer from a fixed terminal `j_*`, turned: the pivots `-p`, the starts `-x`. -/
def StandLayer.fromEnd (l : StandLayer) (z : Box) (s : Bool) : Edge :=
  ⟨-ends z true s, -l.end_ true s, -l.p₀, -z.r₂, -z.r₁, l.d, l.lastT, l.tree true s, fun v p => l.rC v (-p) (ends z true s), fun v p x => l.rA v (-x) (-p), fun u t => (l.C.screen u t).back, fun u t => (l.A.screen u t).back⟩

/-- **The service (7)**: `edgesT z E false s`: the runs along `X` at the fixed terminal; `true`: along `Z` at the fixed start. -/
def edgesT (z : Box) (E : List StandLayer) (u t : ℕ) (a s : Bool) : Steps (List Piece) := do
  if a then do
    let L ← mapL (fun l : StandLayer => l.fromStart z s) E
    edgeT z.c₁ z.c₂ L u t
  else do
    let L ← mapL (fun l : StandLayer => l.fromEnd z s) E
    let r ← edgeT (-z.r₂) (-z.r₁) L u t
    backR r

end RangeLIS.Curve
