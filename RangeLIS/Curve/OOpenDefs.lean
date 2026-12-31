import RangeLIS.Curve.OTermDefs
import RangeLIS.Curve.RIndexDefs

/-!
# O3, one opening: the programs (definitions only)

**Paper:** `lem:opening`.

Source: O3.  Statements: `OOpenStatements.lean`.

`Stair`: a family of profiles as O1 describes it: the first name's profile by its initial value and its unit rises, and for every drop name the last site of the prefix that loses one.  It has at most `1 + 2 V` numbers, whatever the number of names is.
`Block`: one group: its terms (every high layer is one), and two searches, "found by height-path search": the terms with a given terminal, and those that a boundary of the sites cuts.

* `groupT`: one group.  Install every term; "The first name is obtained from zero by a scalar and at most `2V` unit suffix shifts. Visit each of at most `V` drop names in order"; "Find the first output profile by its initial value and its unit rises by bisection"; "find the last decremented site at each drop name by bisection of the output difference".
* `famT`: "Materialize this cut's family as a store initialized by the first profile and updated by one interval per drop, with roots indexed by drop name. This is an independent direct representation for the next group": one persistent sweep over the names (R1).
* `Versions`: "Keep persistent tree versions only for effective changes in a term. Index them by name, starting with the first settled name. A predecessor search serves arbitrary names": the version table after each drop name is a root of its own.
* `groupsT`: a row.  `entryT`: from the reverse row's only profile `y ↦ q_u(μ - y)` to the inputs `Q_u` of the forward row.
* `openT`: "Start with the reverse row. … For the forward row use the direct `q_u` so obtained and O1"; "For the final forward output use O1 and T1 with length `V` to build the signed data of the raw crossing at this date".
* A private calculation is the same program: its caller reads `index` only, "discarding the other results and changing no clock".
* `periodT`: O4, "At each complete period store the R1 difference between the two successive opening matrices".

**The price of the sweeps**: every shift visits the terms that it cuts, every offer those at its terminal; the number of names, of labels and of groups of the enclosing cell does not appear.

**Differences against the text.**  (1) One table of versions for each drop of a group, with shared parts, instead of an index of its own for every term; a lookup is one predecessor search and one table read.  (2) The scalar of a term is read from the direct entrance store at each offer: "Reinsert the scalar whenever making an offer".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Store (Vec Table)
open DynLIS.CubeBlock (K3.first K3.last)

variable {σ : Type}

/-! ### Families of profiles -/

/-- The first name has the value `base` at the first site and rises by one at every site of `rises`; from the name `p.1` on the sites up to `p.2` lose one, for every `p` in `drops`. -/
structure Stair where
  base : ℤ
  rises : List ℤ
  drops : List (ℤ × ℤ)

/-- `f_i(x)`. -/
def Stair.val (S : Stair) (i x : ℤ) : ℤ := S.base + (S.rises.countP fun y => decide (y ≤ x) : ℕ) - (S.drops.countP fun p => decide (p.1 ≤ i ∧ x ≤ p.2) : ℕ)

/-- The events of the sweep over the names `a …`, sites `d … e`. -/
def stairT (a d e : ℤ) (S : Stair) : Steps (List (ℤ × Piece)) := do
  let R ← mapL (fun y => ((a, y, e, 1) : ℤ × Piece)) S.rises
  let D ← mapL (fun p : ℤ × ℤ => ((p.1, d, p.2, -1) : ℤ × Piece)) S.drops
  let E ← appendL R D
  return (a, d, e, S.base) :: E

/-- **The family as an independent direct store.** -/
def famT (a n₁ d e : ℤ) (S : Stair) : Steps Sweep := do
  let E ← stairT a d e S
  rSweepT a n₁ d e E

/-- Reading the store. -/
def famReadT (A : Sweep) : Entry := fun i x => do
  let W ← A.atT i
  match W with
  | none => return 0
  | some W => W.getT x

/-! ### One group -/

/-- **A group for O3**: the terms `0 … N-1`; `ends j`: those with the terminal `j`; `across x`: those with a boundary between the sites `x-1` and `x`. -/
structure Block (σ : Type) where
  N : ℕ
  term : ℕ → TermOps σ
  ends : ℤ → Steps (List ℕ)
  across : ℤ → Steps (List ℕ)

/-- The versions of the weights zero, for the terms `k, k+1, …`. -/
def installT (B : Block σ) : ℕ → ℕ → Table σ → Steps (Table σ)
  | 0, _, T => do tick; return T
  | m + 1, k, T => do
    tick
    let s ← (B.term k).start
    let T' ← T.put k s
    installT B m (k + 1) T'

/-- One more on all sites from `x` on, in the listed terms. -/
def bumpsT (B : Block σ) (x : ℤ) : List ℕ → Table σ → Steps (Table σ)
  | [], T => do tick; return T
  | k :: L, T => do
    tick
    let s ← T.get k
    match s with
    | none => bumpsT B x L T
    | some s => do
      let s' ← (B.term k).bump s x
      let T' ← T.put k s'
      bumpsT B x L T'

/-- "Only terms spanning an internal boundary need a visit." -/
def shiftT (B : Block σ) (x : ℤ) (T : Table σ) : Steps (Table σ) := do
  let L ← B.across x
  bumpsT B x L T

/-- The first name: all its rises. -/
def risesT (B : Block σ) : List ℤ → Table σ → Steps (Table σ)
  | [], T => do tick; return T
  | x :: L, T => do
    tick
    let T' ← shiftT B x T
    risesT B L T'

/-- The best offer of the listed terms at `j`; `f i x` is the direct entrance profile. -/
def bestT (B : Block σ) (f : Entry) (T : Table σ) (i j : ℤ) : List ℕ → Option ℤ → Steps (Option ℤ)
  | [], v => do tick; return v
  | k :: L, v => do
    tick
    let s ← T.get k
    match s with
    | none => bestT B f T i j L v
    | some s => do
      let o ← (B.term k).offer s j
      match o with
      | none => bestT B f T i j L v
      | some o => do
        let u ← f i (B.term k).x₀
        bestT B f T i j L (some (match v with | none => u + o | some v => max v (u + o)))

/-- **An output entry**: "compare offers of terms incident to its terminal". -/
def outputT (B : Block σ) (f : Entry) (T : Table σ) (i j : ℤ) : Steps ℤ := do
  let L ← B.ends j
  let v ← bestT B f T i j L none
  return v.getD 0

/-- The unit rises of `g` after `j`, where its value is `v`; `m` bounds their number and costs nothing. -/
def climbT (e : ℤ) (g : ℤ → Steps ℤ) : ℕ → ℤ → ℤ → Steps (List ℤ)
  | 0, _, _ => do tick; return []
  | m + 1, j, v => do
    tick
    let y ← K3.first (j + 1) e fun x => do
      let u ← g x
      return decide (v < u)
    if e < y then return []
    else
      let r ← climbT e g m y (v + 1)
      return y :: r

/-- The versions of a group: for every name the number of drop names up to it, and for every such number the table of the terms. -/
structure Versions (σ : Type) where
  num : Vec
  tab : Table (Table σ)

/-- The version of the term `k` at the name `i`. -/
def Versions.getT (V : Versions σ) (i : ℤ) (k : ℕ) : Steps (Option σ) := do
  let m ← V.num.get zeroCold i
  let T ← V.tab.get m
  match T with
  | none => return none
  | some T => T.get k

/-- **The drop names in order.**  `m` of them have been done, `T` is the table of the last one; `n₁` is the last name, `d … e` the sites. -/
def dropsT (B : Block σ) (f : Entry) (n₁ d e : ℤ) : List (ℤ × ℤ) → ℤ → Table σ → Versions σ → Steps (List (ℤ × ℤ) × Versions σ)
  | [], _, _, V => do tick; return ([], V)
  | p :: L, m, T, V => do
    tick
    let T' ← (if p.2 < e then shiftT B (p.2 + 1) T else pure T : Steps (Table σ))
    let w ← K3.last d e fun j => do
      let u ← outputT B f T (p.1 - 1) j
      let u' ← outputT B f T' p.1 j
      return decide (u' < u)
    let N ← V.num.set zeroCold p.1 n₁ (m + 1)
    let A ← V.tab.put (m + 1) T'
    let r ← dropsT B f n₁ d e L (m + 1) T' ⟨N, A⟩
    return ((p.1, w) :: r.1, r.2)

/-- **One group**: names `a … n₁`, sites and terminals `d … e`; `S` is the incoming family and `f` its direct store. -/
def groupT (B : Block σ) (a n₁ d e : ℤ) (f : Entry) (S : Stair) : Steps (Stair × Versions σ) := do
  let T₀ ← Table.start 0 B.N
  let T₁ ← installT B B.N 0 T₀
  let T ← risesT B S.rises T₁
  let b ← outputT B f T a d
  let R ← climbT e (outputT B f T a) (e - d).toNat d b
  let n ← lenL S.drops
  let N ← Vec.start a n₁
  let A₀ ← Table.start 0 n
  let A ← A₀.put 0 T
  let D ← dropsT B f n₁ d e S.drops 0 T ⟨N, A⟩
  return (⟨b, R, D.1⟩, D.2)

/-! ### A row -/

/-- What is kept of one group: the direct store of the family at its entrance, and the versions of its terms. -/
structure Kept (σ : Type) where
  store : Sweep
  vers : Versions σ

/-- **A row of groups** from the family `S` on; returned is what is kept of every group, and the last family. -/
def groupsT (a n₁ d e : ℤ) : List (Block σ) → Stair → Steps (List (Kept σ) × Stair)
  | [], S => do tick; return ([], S)
  | B :: L, S => do
    tick
    let A ← famT a n₁ d e S
    let r ← groupT B a n₁ d e (famReadT A) S
    let R ← groupsT a n₁ d e L r.1
    return (⟨A, r.2⟩ :: R.1, R.2)

/-! ### The opening -/

/-- The drop names of `q_u` from the rises of the turned profile, `y` to the name `μ + 1 - y`, which loses one on the sites up to `μ - y`; in the order of the names. -/
def dropNamesT (μ : ℤ) : List ℤ → List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | [], A => do tick; return A
  | y :: L, A => do tick; dropNamesT μ L ((μ + 1 - y, μ - y) :: A)

/-- **The inputs `Q_u`**: the first name has the profile zero. -/
def entryT (μ : ℤ) (S : Stair) : Steps Stair := do
  let D ← dropNamesT μ S.rises []
  return ⟨0, [], D⟩

/-- The signed rectangles of the family on the names `a … μ` and the terminals `μ … b`. -/
def crossT (a μ b : ℤ) (S : Stair) : Steps (List Rect) := do
  let R ← mapL (fun y => ((⟨a, μ, max y μ, b⟩, 1) : Rect)) S.rises
  let D ← filterL (fun p : ℤ × ℤ => decide (μ ≤ p.2)) S.drops
  let D' ← mapL (fun p : ℤ × ℤ => ((⟨p.1, μ, μ, p.2⟩, -1) : Rect)) D
  let E ← appendL R D'
  return (⟨a, μ, μ, b⟩, S.base) :: E

/-- **What an opening keeps**: the searches of both rows on their own generations, the direct stores of the last family of each row (`exit`: the values that P4 adds its changes to, on all terminals `a … b`; `turn`: the turned profile behind the last group, on the heights `0 … μ - a`), the signed rectangles of the crossing, and their R1 index. -/
structure Opening (σ : Type) where
  back : List (Kept σ)
  front : List (Kept σ)
  exit : Sweep
  turn : Sweep
  rects : List Rect
  index : RectIndex

/-- **One opening.**  `back`: the groups of the turned row, on the heights `0 … μ - a`; `front`: those of the forward row, on `a … b`. -/
def openT (a μ b : ℤ) (back front : List (Block σ)) : Steps (Opening σ) := do
  let r ← groupsT 0 0 0 (μ - a) back ⟨0, [], []⟩
  let Q ← entryT μ r.2
  let f ← groupsT a μ a b front Q
  let E ← famT a μ a b f.2
  let T ← famT 0 0 0 (μ - a) r.2
  let X ← crossT a μ b f.2
  let I ← rectsT a μ μ b X
  return ⟨r.1, f.1, E, T, X, I⟩

/-- **The signed comparison of a complete period**: the later opening `X'` against the earlier one `X`. -/
def periodT (a μ b : ℤ) (X X' : List Rect) : Steps RectIndex := do
  let N ← mapL (fun r : Rect => ((r.1, -r.2) : Rect)) X
  let D ← appendL X' N
  rectsT a μ μ b D

end RangeLIS.Curve.Low
