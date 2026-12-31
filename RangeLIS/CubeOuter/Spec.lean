module

public import RangeLIS.CostModel
public import DynLIS.Cube.DirectReplay

/-!
# Outer half of the `Õ(n^(1/3))` algorithm: the vocabulary (definitions only)

What a block does with the profile that enters it, and the chain of blocks. The inside of a block (leg profiles, short transfers)
is the other half; what is used of it is `LegsGoodS` and `ShortGoodS` in `CubeBlock/Programs.lean`. The statements to prove:
`CubeOuter/Contracts.lean`.

**Setting.** A block is the strip `l < position ≤ r`. `X : Grid` are the present points, `Y` those when the block was built. Values
are integers, equal values are allowed; there are no private labels. `D i` is the profile that enters: the length of the best
chain before the strip with values at most `i`. A *threshold* `i` splits a chain into values `≤ i` before and `> i` inside.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

/-- Counted computations: `RangeLIS/CostModel.lean`. -/
abbrev Run (α : Type) := RangeLIS.Steps α

/-- The logarithm in all bounds. -/
def lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- One unit of cost: `c` and `e` are constants of the part that proves the bound, `κ` bounds one reading of `D`. -/
structure Price where
  c : ℕ
  e : ℕ

def Price.unit (P : Price) (n κ : ℕ) : ℕ := P.c * lg n ^ P.e * (κ + 1)

/-! ### Profiles and what enters or leaves a block -/

/-- The profile of a set of tails. -/
def IsProfile (D : ℤ → ℤ) : Prop := ∃ s : Finset ℤ, ∀ i, D i = ((s.filter (· ≤ i)).card : ℤ)

/-- The values `first ≤ i < stop`; no `stop` means no end. Not empty when `first < stop`. -/
structure Jump where
  first : ℤ
  stop : Option ℤ

def Jump.At (I : Jump) (i : ℤ) : Prop := I.first ≤ i ∧ ∀ b ∈ I.stop, i < b

instance (I : Jump) (i : ℤ) : Decidable (I.At i) := inferInstanceAs (Decidable (_ ∧ _))

/-- `1` on the interval, `0` elsewhere and if there is none. -/
def bump (o : Option Jump) (i : ℤ) : ℤ := if ∃ I ∈ o, I.At i then 1 else 0

/-- `hi` is `lo`, raised by one on the interval. -/
def Raised (lo hi : ℤ → ℤ) (o : Option Jump) : Prop := ∀ i, hi i = lo i + bump o i

/-- The best chain at positions `≤ x` with values `≤ j`: the reference store of the correctness proof. -/
abbrev front (a : Arr) (x j : ℤ) : ℤ := trueStore a x j

/-! ### One column: the target `q` is `(r, j)`, or a pivot -/

/-- Chains that pass the start of the strip at threshold `i` and end in the corner `q`. -/
def entry (D : ℤ → ℤ) (X : Grid) (l i : ℤ) (q : Point) : ℤ := D i + score X (l, i) q

/-- `i` is a best threshold for `q` among those `≥ a` (`none`: among all). -/
def Winner (a : Option ℤ) (D : ℤ → ℤ) (X : Grid) (l : ℤ) (q : Point) (i : ℤ) : Prop :=
  ((∀ x ∈ a, x ≤ i) ∧ i ≤ q.2) ∧ ∀ i', (∀ x ∈ a, x ≤ i') → i' ≤ q.2 → entry D X l i' q ≤ entry D X l i q

/-- `g` is the best value for the target `q`; for `a = none` and `q = (r, j)` it is the profile that leaves, at `j`. -/
def IsBest (a : Option ℤ) (D : ℤ → ℤ) (X : Grid) (l : ℤ) (q : Point) (g : ℤ) : Prop :=
  ∃ i, Winner a D X l q i ∧ entry D X l i q = g

/-- What a probe returns. -/
structure Found where
  value : ℤ
  lo : ℤ
  hi : ℤ

/-- `hi` is the greatest winner; `lo` is a winner, and no row value separates it from a smaller winner.
`V` are the values that have a row, at least all values in the strip. -/
def Ends (a : Option ℤ) (V : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (l : ℤ) (q : Point) (f : Found) : Prop :=
  Winner a D X l q f.lo ∧ Winner a D X l q f.hi ∧ entry D X l f.lo q = f.value ∧
    ∀ i, Winner a D X l q i → i ≤ f.hi ∧ ∀ v ∈ V, i < v → f.lo < v

/-- Every value of the strip has a row. -/
def HasRows (V : Finset ℤ) (X : Grid) (l r : ℤ) : Prop := ∀ z ∈ X, l < z.1 → z.1 ≤ r → z.2 ∈ V

/-- `S` has every value at which one of the two profiles or a point of the strip can matter. -/
def Keys (S : Finset ℤ) (D D' : ℤ → ℤ) (X X' : Grid) (l r : ℤ) : Prop :=
  HasRows S X l r ∧ HasRows S X' l r ∧ ∀ i, D i ≠ D (i - 1) ∨ D' i ≠ D' (i - 1) → i ∈ S

/-- `hi` has the point `z` in the strip, and `lo` is `hi` without it. -/
structure Grew (lo hi : Grid) (z : Point) (l r : ℤ) : Prop where
  sorted : Sorted hi
  mem : z ∈ hi
  eq : lo = hi.erase z
  left : l < z.1
  right : z.1 ≤ r

/-! ### Windows and pivots -/

/-- A window of the scale `T 2^k`: the values `(a, b]`, where `none` is infinite. -/
structure Win where
  a : Option ℤ
  b : Option ℤ
  k : ℕ
  deriving DecidableEq

def Win.Covers (w : Win) (i j : ℤ) : Prop := (∀ a ∈ w.a, a ≤ i) ∧ ∀ b ∈ w.b, j ≤ b

def Win.Holds (w : Win) (y : ℤ) : Prop := (∀ a ∈ w.a, a < y) ∧ ∀ b ∈ w.b, y ≤ b

/-- The last column of the window stands for all later ones. -/
def Win.clamp (w : Win) (j : ℤ) : ℤ := w.b.elim j (min j)

instance (w : Win) (i j : ℤ) : Decidable (w.Covers i j) := inferInstanceAs (Decidable (_ ∧ _))
instance (w : Win) (y : ℤ) : Decidable (w.Holds y) := inferInstanceAs (Decidable (_ ∧ _))

/-- The first and last window of a scale are unbounded; `pairs` gives them ends just outside all values of `Y`. -/
def Win.of (Y : Grid) (k : ℕ) (u : ℤ × ℤ) : Win :=
  ⟨if u.1 ≤ Fixed.bottom Y then none else some u.1, if Fixed.top Y ≤ u.2 then none else some u.2, k⟩

/-- The windows of `DirectLIS.Fixed.block`. -/
def winsOf (T M : ℕ) (Y : Grid) (l r : ℤ) : Finset Win :=
  (scales T M).biUnion fun k => (Fixed.pairs Y l r (400 * (T * 2 ^ k))).image (Win.of Y k)

/-- The points of a list in the strip and in a window. -/
def Win.pts (w : Win) (Y : Grid) (l r : ℤ) : Grid := Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r) && decide (w.Holds z.2)

/-- The rank of a point of the window: the longest chain of the window that ends in it. -/
def Win.rank (w : Win) (Y : Grid) (l r : ℤ) (z : Point) : ℕ :=
  lis (((w.pts Y l r).filter fun p => decide (p.1 ≤ z.1 ∧ p.2 < z.2)).map Prod.snd) + 1

/-- The sampled layer `x`, or nothing if it is too large. -/
def Win.layer (w : Win) (Y : Grid) (l r : ℤ) (T c x : ℕ) : Finset Point :=
  let L := (w.pts Y l r).toFinset.filter fun z => w.rank Y l r z = x
  if L.card * (T * 2 ^ w.k) ≤ c * (w.pts Y l r).length then L else ∅

variable {M R : ℕ}

/-- The pivots of a window. -/
def Win.pivots (w : Win) (Y : Grid) (l r : ℤ) (T c : ℕ) (ω : Tape (Shared.Scale M) R) (q : Fin R) : Finset Point :=
  w.layer Y l r T c (ω (Shared.tag M w.k) q)

/-- Some window of the scale `T` contains the pair, or a pivot lies on a best chain for it. -/
def Covered (T M c : ℕ) (X Y : Grid) (l r : ℤ) (ω : Tape (Shared.Scale M) R) : Prop :=
  ∀ i j, i ≤ j → ∃ w ∈ winsOf T M Y l r, w.Covers i j ∧
    (w.k = 0 ∨ ∃ q, ∃ p ∈ w.pivots Y l r T c ω q, i ≤ p.2 ∧ p.2 ≤ j ∧ route X (l, i) (r, j) p = score X (l, i) (r, j))

/-! ### The matrices of the row trees -/

/-- Rows are values `v` of the window (threshold `v − 1`), columns are values `j`. -/
def shortM (D : ℤ → ℤ) (X : Grid) (l r : ℤ) (w : Win) (v j : ℤ) : Option ℤ :=
  if v ≤ w.clamp j then some (entry D X l (v - 1) (r, w.clamp j)) else none

/-- Rows are values, columns are numbers of pivots (the last pivot stands for all later numbers). -/
def firstM (D : ℤ → ℤ) (X : Grid) (l : ℤ) (ps : List Point) (v t : ℤ) : Option ℤ :=
  if 0 ≤ t then (ps[min t.toNat (ps.length - 1)]?).bind fun p => if v ≤ p.2 then some (entry D X l (v - 1) p) else none else none

/-- Rows are numbers of pivots, columns are values; `W t` is the best chain up to pivot `t`. -/
def secondM (W : ℕ → ℤ) (X : Grid) (r : ℤ) (w : Win) (ps : List Point) (t j : ℤ) : Option ℤ :=
  if 0 ≤ t then (ps[t.toNat]?).bind fun p =>
    if p.2 ≤ w.clamp j then some (W t.toNat + score X p (r, w.clamp j)) else none else none

/-- Pivots in the order of the trees: values go up, positions go down. -/
def Stairs (ps : List Point) : Prop := ps.Pairwise fun p q => p.2 ≤ q.2 ∧ q.1 < p.1

/-- What a row tree needs of its matrix: a staircase of entries where a later row, once it wins, keeps winning. -/
structure Staircase (m : ℤ → ℤ → Option ℤ) (rows : List ℤ) (cols : Set ℤ) : Prop where
  sorted : rows.Pairwise (· < ·)
  start : ∀ v ∈ rows, ∀ j, (∀ c ∈ cols, j < c) → m v j = none
  jump : ∀ v ∈ rows, ∀ j j', j ≤ j' → (∀ c ∈ cols, ¬ (j < c ∧ c ≤ j')) → m v j = m v j'
  down : ∀ v ∈ rows, ∀ v' ∈ rows, ∀ j j', v ≤ v' → j ≤ j' → m v' j ≠ none → m v j ≠ none ∧ m v j' ≠ none ∧ m v' j' ≠ none
  cross : ∀ v ∈ rows, ∀ v' ∈ rows, ∀ j j', v ≤ v' → j ≤ j' → ∀ x y z w, m v j = some x → m v' j = some y → m v j' = some z →
    m v' j' = some w → z + y ≤ x + w

/-- The best row of a column, the least (`tie = false`) or the greatest one. -/
def Extreme (m : ℤ → ℤ → Option ℤ) (rows : List ℤ) (tie : Bool) (j : ℤ) : Option (ℤ × ℤ) → Prop
  | none => ∀ v ∈ rows, m v j = none
  | some (x, v) => v ∈ rows ∧ m v j = some x ∧
      ∀ v' ∈ rows, ∀ x', m v' j = some x' → x' < x ∨ (x' = x ∧ if tie then v' ≤ v else v ≤ v')

/-- Rows with no mark between them kept their difference in every column. -/
def Marked (m m' : ℤ → ℤ → Option ℤ) (rows : List ℤ) (marks : List ℤ) : Prop :=
  (∀ v ∈ rows, ∀ j, m v j = none ↔ m' v j = none) ∧
  ∀ v ∈ rows, ∀ v' ∈ rows, v ≤ v' → (∀ b ∈ marks, ¬ (v < b ∧ b ≤ v')) → ∀ j x y x' y',
    m v j = some x → m v' j = some y → m' v j = some x' → m' v' j = some y' → y - x = y' - x'

/-! ### What the inside of a block reports -/

/-- Columns `c0 … c1` whose set of gaining thresholds is `r0 … r1`; `none` is infinite. -/
structure Band where
  c0 : ℤ
  c1 : Option ℤ
  r0 : Option ℤ
  r1 : ℤ

def Band.Col (b : Band) (j : ℤ) : Prop := b.c0 ≤ j ∧ ∀ c ∈ b.c1, j ≤ c

def Band.Row (b : Band) (i : ℤ) : Prop := (∀ c ∈ b.r0, c ≤ i) ∧ i ≤ b.r1

/-- The bands describe where the short transfer of the window grew, in the order of the columns. -/
def IsBands (w : Win) (lo hi : Grid) (l r : ℤ) (bs : List Band) : Prop :=
  (∀ i j, i ≤ j → w.Covers i j → (score hi (l, i) (r, j) ≠ score lo (l, i) (r, j) ↔ ∃ b ∈ bs, b.Col j ∧ b.Row i)) ∧
    bs.Pairwise (fun b b' => ∃ c ∈ b.c1, c < b'.c0) ∧
    ∀ b ∈ bs, (b.r0 = none → w.a = none) ∧ ∀ c ∈ b.r0, w.a = some c ∨ (w.Holds c ∧ ∃ z ∈ hi, l < z.1 ∧ z.1 ≤ r ∧ z.2 = c)

end DynLIS.CubeOuter
