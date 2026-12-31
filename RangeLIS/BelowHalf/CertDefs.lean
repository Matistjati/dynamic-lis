module

public import RangeLIS.BelowHalf.PartDefs
public import RangeLIS.CubeOuter.CutRoom
public import RangeLIS.CubeBlock.CutsRank

/-!
# Range LIS with both operations below `√n`, part 6: sampled layers and the certificate (definitions only)

Statements: `CertLayer.lean`, `CertCount.lean`.

A high term has the points `Z` of its span at birth, `m` of them, with longest chain `H`. The *rank* of a point is the length of the longest chain that ends
there (`CubeBlock.rank`). A *layer* is all points of one rank, by increasing height; it is empty if there are more than `B m / H` of them. `layersS`
makes one layer for each of the given numbers; multiple ones stay.

**The certificate** (`Cert`) is about pairs of heights only, not about names or weights. A layer *attains* the pair `(i, j)` if the best way through one of
its marks is as good as the score, for the points that are there **now**. `Cert`: more than three quarters of the layers attain, for every pair of
the term. For a ticket it is assumed for both versions; `Cert.both` (`CertCount.lean`) gives more than half of the layers right for both, also if
the two pairs differ.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS.CubeBlock (rank)
open DynLIS.CubeOuter.O2 (ranks oneLayer byKeyR)

/-! ### Layers -/

/-- The points of rank `r`, by column. -/
def level (Z : List Point) (r : ℕ) : List Point := Z.filter fun p => decide (rank Z p = r)

/-- **A layer**: the points of rank `r` by increasing height, or nothing if they are more than `B |Z| / H`. -/
def layer (B H : ℕ) (Z : List Point) (r : ℕ) : List Point := if (level Z r).length * H ≤ B * Z.length then (level Z r).reverse else []

def maxS : List (Point × ℕ) → Steps ℕ
  | [] => do tick; return 0
  | q :: qs => do
    tick
    let r ← maxS qs
    return max q.2 r

/-- The longest chain, and one layer for each word `w`, that of rank `1 + w mod H`. `Z` is given by column. -/
def layersS (B : ℕ) (ws : List ℕ) (Z : List Point) : Steps (ℕ × List (List Point)) := do
  let m ← lenL Z
  let rs ← ranks .nil Z
  let H ← maxS rs
  let rk ← ofPair (msort byKeyR m rs)
  let ls ← traverseL (fun w => do tick; oneLayer H B m rk (1 + w % H)) ws
  return (H, ls)

/-! ### Attaining, and the certificate -/

variable (Z : List Point) (x₀ x₁ : ℤ)

/-- The way from row `i` through the vertex `p` to row `j`, for the present points `Z`: `A(i, p) + B(p, j)`. -/
def through (p : Point) (i j : ℤ) : ℤ := score Z (x₀, i) p + score Z p (x₁, j)

/-- Some mark of the layer that may be used for `(i, j)` is on a best chain. -/
def Attains (M : List Point) (i j : ℤ) : Prop := ∃ p ∈ M, i ≤ p.2 ∧ p.2 ≤ j ∧ through Z x₀ x₁ p i j = strip Z x₀ x₁ i j

instance (M : List Point) (i j : ℤ) : Decidable (Attains Z x₀ x₁ M i j) := inferInstanceAs (Decidable (∃ p ∈ M, _))

/-- **The three-quarter certificate** of the term `t` with the layers `Ls`, for the present points `Z`. -/
def Cert (t : Term) (Ls : List (List Point)) : Prop :=
  ∀ i j, t.Has i j → 3 * Ls.length < 4 * (Ls.filter fun M => decide (Attains Z x₀ x₁ M i j)).length

/-- `Z` and `Z'` differ in at most `k` points of the box `(u, v]`. -/
def Apart (u v : Point) (k : ℕ) (Z Z' : List Point) : Prop :=
  ((boxOf u v Z).filter fun z => decide (z ∉ Z')).length + ((boxOf u v Z').filter fun z => decide (z ∉ Z)).length ≤ k

instance (u v : Point) (k : ℕ) (Z Z' : List Point) : Decidable (Apart u v k Z Z') := inferInstanceAs (Decidable (_ ≤ _))

end RangeLIS.BelowHalf
