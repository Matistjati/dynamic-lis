module

public import RangeLIS.BelowHalf.GridTurn
public import RangeLIS.CubeOuter.CutTails

/-!
# Range LIS with both operations below `√n`, part 6: one partition of the pairs of heights (definitions only)

Statements: `PartBins.lean`, `PartCross.lean`, `PartTree.lean`, `PartBuild.lean`. Sampled layers and the certificate: `CertDefs.lean`.

Points `Z` in a strip of columns `(x₀, x₁]`; `H(i, j) = strip Z x₀ x₁ i j`. An interval `[a, b]` of heights is split at the midpoint
`c = ⌊(a + b + 1)/2⌋` into `[a, c - 1]` and `[c, b]` if it has more than `P` points in `(a, b]`. The pairs `i < c ≤ j` are handled at this node.

**Parameters.** `P`: the cutoff; `S`: the scale; `B`: how many bins there are to a scale. The proof on paper has `B = 256`. The theorems hold for all `B ≥ 2`, `S ≥ 1`,
so that tests with few points come to every branch.

**Bins** (`binNo`). Scores below `B S` have bins of width `S`; those in `[B 2^e S, 2 B 2^e S)` have bins of width `2^e S`. `H(i, c)` and `H(c, j)` are
monotone, so each bin is an interval of heights. Products of two bins are rectangles; those of two low bins (below `B S`) are merged into one.

**Terms.** A rectangle has starts `[l, h]`, ends `[v, w]` and *span* `(l, w]`: the heights of the points that its scores depend on. A leaf `[a, b]` has all pairs
`a ≤ i ≤ j ≤ b`. Each term gets its number and its points, in the order of the columns.

**Programs.** `runs` reads the points in the order of their heights with one patience step for each (`O2.push`), and closes a run when the bin
changes. The starts are done by the same program after half a turn. `partS` is the whole partition. `nearS` walks down one path.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS.CubeOuter (lg)
open DynLIS.CubeOuter.O2 (push byKey)

/-! ### Terms and trees -/

inductive Kind where
  | leaf | low | high
deriving DecidableEq, Repr

/-- The test of the programs: one look at the constructor. -/
def Kind.isHigh : Kind → Bool
  | .high => true
  | _ => false

theorem Kind.isHigh_iff {k : Kind} : k.isHigh = true ↔ k = .high := by cases k <;> simp [Kind.isHigh]

/-- Starts `[l, h]`, ends `[v, w]`. For a leaf `[a, b]` both are `[a, b]`. -/
structure Term where
  kind : Kind
  l : ℤ
  h : ℤ
  v : ℤ
  w : ℤ
deriving DecidableEq, Repr

/-- The pair belongs to the term. -/
def Term.Has (t : Term) (i j : ℤ) : Prop := t.l ≤ i ∧ i ≤ t.h ∧ t.v ≤ j ∧ j ≤ t.w ∧ i ≤ j

instance (t : Term) (i j : ℤ) : Decidable (t.Has i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- A point at height `y` is in the span. -/
def Term.Sees (t : Term) (y : ℤ) : Prop := t.l < y ∧ y ≤ t.w

instance (t : Term) (y : ℤ) : Decidable (t.Sees y) := inferInstanceAs (Decidable (_ ∧ _))

/-- A term with its number and the points of its span. -/
structure Entry where
  id : ℕ
  term : Term
  pts : List Point

inductive Part where
  | leaf (e : Entry)
  | node (c : ℤ) (es : List Entry) (L R : Part)

/-- All terms, in the order of their numbers. -/
def Part.entries : Part → List Entry
  | .leaf e => [e]
  | .node _ es L R => es ++ (L.entries ++ R.entries)

/-- The number of splits. -/
def Part.splits : Part → ℕ
  | .leaf _ => 0
  | .node _ _ L R => L.splits + R.splits + 1

/-- The points with heights in `(a, b]`. -/
def band (Z : List Point) (a b : ℤ) : List Point := Z.filter fun z => decide (a < z.2 ∧ z.2 ≤ b)

/-! ### Bins -/

/-- The number of the bin of a score. It is below `B` exactly for scores below `B S`. -/
def binNo (B S x : ℕ) : ℕ := B * Nat.log 2 (x / (B * S)) + x / (S * 2 ^ Nat.log 2 (x / (B * S)))

/-- An interval of heights with one bin number; `low` if this is below `B`. -/
structure Bin where
  lo : ℤ
  hi : ℤ
  low : Bool
deriving DecidableEq, Repr

/-- The runs of equal bins up to `hi`; the present one starts at `st`. `t`: the tails of the points read; `wd = 2^e S`: the present width. -/
def runs (B : ℕ) (hi : ℤ) : Ordnode ℤ → (e wd : ℕ) → ℤ → List Point → Steps (List Bin)
  | t, e, wd, st, [] => do
    tick
    return [⟨st, hi, decide (B * e + Ordnode.size t / wd < B)⟩]
  | t, e, wd, st, p :: ks => do
    tick
    let k := B * e + Ordnode.size t / wd
    let t' ← push p.1 t
    let x := Ordnode.size t'
    let big := decide (2 * B * wd ≤ x)
    let e' := if big then e + 1 else e
    let wd' := if big then 2 * wd else wd
    if B * e' + x / wd' = k then runs B hi t' e' wd' st ks
    else if p.2 ≤ st then runs B hi t' e' wd' p.2 ks
    else
      let r ← runs B hi t' e' wd' p.2 ks
      return ⟨st, p.2 - 1, decide (k < B)⟩ :: r

/-- The bins of `j ↦ H(c, j)` for `lo ≤ j ≤ hi`; `Z` are the points with heights in `(c, hi]`. -/
def binsS (B S : ℕ) (lo hi : ℤ) (Z : List Point) : Steps (List Bin) := do
  let m ← lenL Z
  let K ← ofPair (msort byKey m Z)
  runs B hi .nil 0 S lo K

/-! ### The rectangles of a node -/

/-- The last height of the low bins at the front, or `d`. -/
def lastLow : ℤ → List Bin → Steps ℤ
  | d, [] => do tick; return d
  | d, x :: xs => do
    tick
    if x.low then lastLow x.hi xs else return d

/-- The products of the starts `s` with all ends, except low with low, in front of `acc`. -/
def rowS (s : Bin) (acc : List Term) : List Bin → Steps (List Term)
  | [] => do tick; return acc
  | x :: xs => do
    tick
    let r ← rowS s acc xs
    return if s.low && x.low then r else ⟨.high, s.lo, s.hi, x.lo, x.hi⟩ :: r

def gridS (J : List Bin) (acc : List Term) : List Bin → Steps (List Term)
  | [] => do tick; return acc
  | s :: A => do
    tick
    let r ← gridS J acc A
    rowS s r J

/-- The terms for `a ≤ i < c ≤ j ≤ b`, from the points in `(a, c]` and in `(c, b]`. -/
def crossS (B S : ℕ) (a c b : ℤ) (below above : List Point) : Steps (List Term) := do
  let Z' ← mapL (turnP 0 0) below
  let A' ← binsS B S (1 - c) (-a) Z'
  let J ← binsS B S c b above
  let u ← lastLow (1 - c) A'
  let w ← lastLow c J
  let A ← mapL (fun x : Bin => (⟨-x.hi, -x.lo, x.low⟩ : Bin)) A'
  gridS J [⟨.low, -u, c - 1, c, w⟩] A

/-- Number the terms from `id` on, and give each its points out of `Z`. -/
def entriesS (Z : List Point) : ℕ → List Term → Steps (List Entry)
  | _, [] => do tick; return []
  | id, t :: ts => do
    tick
    let ps ← filterL (fun z => decide (t.l < z.2 ∧ z.2 ≤ t.w)) Z
    let r ← entriesS Z (id + 1) ts
    return ⟨id, t, ps⟩ :: r

/-! ### The partition -/

/-- **The partition of `[a, b]`** with terms numbered from `id` on, and the next free number. `Z`: the points with heights in `(a, b]`, by column. The
first argument is fuel; `(b - a).toNat + 1` is enough. -/
def partS (B S P : ℕ) : ℕ → ℤ → ℤ → ℕ → List Point → Steps (Part × ℕ)
  | 0, a, b, id, Z => do
    tick
    return (.leaf ⟨id, ⟨.leaf, a, b, a, b⟩, Z⟩, id + 1)
  | f + 1, a, b, id, Z => do
    tick
    let m ← lenL Z
    if m ≤ P then return (.leaf ⟨id, ⟨.leaf, a, b, a, b⟩, Z⟩, id + 1)
    let c := (a + b + 1) / 2
    let below ← filterL (fun z => decide (z.2 ≤ c)) Z
    let above ← filterL (fun z => decide (c < z.2)) Z
    let ts ← crossS B S a c b below above
    let es ← entriesS Z id ts
    let q ← lenL es
    let inner ← filterL (fun z => decide (z.2 ≤ c - 1)) below
    let L ← partS B S P f a (c - 1) (id + q) inner
    let R ← partS B S P f c b L.2 above
    return (.node c es L.1 R.1, R.2)

/-! ### Walking down -/

/-- The terms at the nodes on the path to the height `y`. -/
def nearS (y : ℤ) : Part → Steps (List Entry)
  | .leaf e => do tick; return [e]
  | .node c es L R => do
    tick
    let r ← if y < c then nearS y L else nearS y R
    appendL es r

/-- The terms with a point at height `y` in their span. -/
def incidentS (y : ℤ) (p : Part) : Steps (List Entry) := do
  let es ← nearS y p
  filterL (fun e => decide (e.term.Sees y)) es

/-- The term of a pair. -/
def findS (i j : ℤ) (p : Part) : Steps (Option Entry) := do
  let es ← nearS i p
  let r ← filterL (fun e => decide (e.term.Has i j)) es
  return r.head?

/-! ### What is right -/

/-- How many terms a node can have, for at most `N` points. -/
def perNode (B N : ℕ) : ℕ := (B * (lg N + 1)) ^ 2 + 1

/-- **The terms of one node are right** for the scores `H`. -/
structure Crossing (H : ℤ → ℤ → ℤ) (B S : ℕ) (a c b : ℤ) (ts : List Term) : Prop where
  shape : ∀ t ∈ ts, t.kind ≠ .leaf ∧ a ≤ t.l ∧ t.l ≤ t.h ∧ t.h < c ∧ c ≤ t.v ∧ t.v ≤ t.w ∧ t.w ≤ b
  cover : ∀ i j, a ≤ i → i < c → c ≤ j → j ≤ b → ∃ t ∈ ts, t.Has i j
  once : ts.Pairwise fun t t' => ∀ i j, ¬ (t.Has i j ∧ t'.Has i j)
  low : ∀ t ∈ ts, t.kind = .low → H t.l t.w < 2 * (B * S)
  high : ∀ t ∈ ts, t.kind = .high → B * S ≤ H t.l t.w ∧ B * (H t.l t.w - H t.h t.v) ≤ 2 * H t.l t.w

/-- **A right partition of `[a, b]`** for the points `Z` in the strip `(x₀, x₁]`; a node has at most `Q` terms. -/
inductive IsPart (Z : List Point) (x₀ x₁ : ℤ) (B S P Q : ℕ) : ℤ → ℤ → Part → Prop
  | leaf {a b : ℤ} {e : Entry} : a ≤ b → e.term = ⟨.leaf, a, b, a, b⟩ → e.pts = band Z a b → e.pts.length ≤ P → IsPart Z x₀ x₁ B S P Q a b (.leaf e)
  | node {a b : ℤ} {es : List Entry} {L R : Part} : a < b → P < (band Z a b).length →
      Crossing (strip Z x₀ x₁) B S a ((a + b + 1) / 2) b (es.map Entry.term) → es.length ≤ Q → (∀ e ∈ es, e.pts = band Z e.term.l e.term.w) →
      IsPart Z x₀ x₁ B S P Q a ((a + b + 1) / 2 - 1) L → IsPart Z x₀ x₁ B S P Q ((a + b + 1) / 2) b R →
      IsPart Z x₀ x₁ B S P Q a b (.node ((a + b + 1) / 2) es L R)

end RangeLIS.BelowHalf
