import RangeLIS.Curve.SRawDefs

/-!
# S4, first paragraph: known masks on an ordered list (definitions only)

**Paper:** `lem:flags`, `lem:term-tests`.

"A known mask with the endpoint functions of paper 2, ends, can be applied on an ordered list in `≲ 1` time beyond the list itself.  Classify `(x, j)` as below, in, or above the affected sites at column `j`, using the nonincreasing ends, including empty columns with adjacent ends.
These three labels are nondecreasing along ordered points and certify constancy if both diagonal labels agree.  By bisection mark at most two boxes with unequal labels and apply the signed unit on the sublist with both labels inside.  Accumulate constants and flags lazily."

`Patch`: a sign and the two ends `[lo j, hi j]` of column `j`.  `sumsT`: the lazy sums: a sign at the first place and its opposite behind the last one, and one pass at the end.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

/-- A known mask: one more (`up`) or one less on the sites `lo j … hi j` of every column `j`; empty if `hi j = lo j - 1`. -/
structure Patch where
  up : Bool
  lo : ℤ → Steps ℤ
  hi : ℤ → Steps ℤ

/-- The mask. -/
def Patch.Mask (p : Patch) (x j : ℤ) : Prop := (p.lo j).val ≤ x ∧ x ≤ (p.hi j).val

/-- The difference that the masks make together. -/
def sumOf (ps : List Patch) : Mat := fun x j => (ps.map fun p => if (p.lo j).val ≤ x ∧ x ≤ (p.hi j).val then BelowHalf.Dual.sign p.up else 0).sum

/-- The ends of the columns `c₀ … c₁`, as in "Ends" of paper 2; `a`: the price of reading one end. -/
structure Patch.Good (p : Patch) (c₀ c₁ : ℤ) (a : ℕ) : Prop where
  lo : ∀ j k, c₀ ≤ j → j ≤ k → k ≤ c₁ → (p.lo k).val ≤ (p.lo j).val
  hi : ∀ j k, c₀ ≤ j → j ≤ k → k ≤ c₁ → (p.hi k).val ≤ (p.hi j).val
  near : ∀ j, c₀ ≤ j → j ≤ c₁ → (p.lo j).val ≤ (p.hi j).val + 1
  cost : ∀ j, c₀ ≤ j → j ≤ c₁ → (p.lo j).cost ≤ a ∧ (p.hi j).cost ≤ a

/-- "Not below" (`top = false`) or "above" (`top = true`), for one corner of the box at place `i`. -/
def labelT (p : Patch) (top : Bool) (corner : Box → ℤ × ℤ) (A : Array Box) (i : ℕ) : Steps Bool := do
  tick
  match A[i]? with
  | none => return true
  | some b =>
    if top then
      let u ← p.hi (corner b).2
      return decide (u < (corner b).1)
    else
      let u ← p.lo (corner b).2
      return decide (u ≤ (corner b).1)

/-- One mask: `X` has the lazy sums, `Z` the flags. -/
def patchT (A : Array Box) (p : Patch) (X : Array ℤ) (Z : Array Bool) : Steps (Array ℤ × Array Bool) := do
  let i₁ ← bisT (labelT p false (fun b => (b.r₁, b.c₁)) A) (A.size + 1) 0 A.size
  let j₁ ← bisT (labelT p false (fun b => (b.r₂, b.c₂)) A) (A.size + 1) 0 A.size
  let i₂ ← bisT (labelT p true (fun b => (b.r₁, b.c₁)) A) (A.size + 1) 0 A.size
  let j₂ ← bisT (labelT p true (fun b => (b.r₂, b.c₂)) A) (A.size + 1) 0 A.size
  let X₁ ← (if i₁ < j₂ then writeA X i₁ (X.getD i₁ 0 + BelowHalf.Dual.sign p.up) else pure X)
  let X₂ ← (if i₁ < j₂ then writeA X₁ j₂ (X₁.getD j₂ 0 - BelowHalf.Dual.sign p.up) else pure X₁)
  let Z₁ ← (if j₁ < i₁ then writeA Z j₁ true else pure Z)
  let Z₂ ← (if j₂ < i₂ then writeA Z₁ j₂ true else pure Z₁)
  return (X₂, Z₂)

def patchesT (A : Array Box) : List Patch → Array ℤ → Array Bool → Steps (Array ℤ × Array Bool)
  | [], X, Z => do tick; return (X, Z)
  | p :: ps, X, Z => do
    tick
    let r ← patchT A p X Z
    patchesT A ps r.1 r.2

/-- The pass at the end; `s`: the sum until now. -/
def sumsT (X : Array ℤ) (Z : Array Bool) : ℕ → ℕ → ℤ → Steps (List (Option ℤ))
  | _, 0, _ => do tick; return []
  | i, m + 1, s => do
    tick
    let R ← sumsT X Z (i + 1) m (s + X.getD i 0)
    return (if Z.getD i false then none else some (s + X.getD i 0)) :: R

def masksT (ps : List Patch) (L : List Box) : Steps (List (Option ℤ)) := do
  let A ← toArrayL L
  let x ← replicateL (A.size + 1) (0 : ℤ)
  let z ← replicateL (A.size + 1) false
  let X ← toArrayL x
  let Z ← toArrayL z
  let r ← patchesT A ps X Z
  sumsT r.1 r.2 0 A.size 0

/-- **The screen of known masks.** -/
def maskScreen (ps : List Patch) : Screen where
  points L := do
    let B ← mapL (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) L
    let R ← masksT ps B
    mapL (fun o : Option ℤ => o.getD 0) R
  test := masksT ps

/-- "Arbitrary known stripes use the same test": the rows `u … v`. -/
def stripe (up : Bool) (u v : ℤ) : Patch := ⟨up, fun _ => ⟨u, 1⟩, fun _ => ⟨v, 1⟩⟩

/-- "A known added or removed *rectangle* also works": the rows `u … v` and the columns `c … d`. -/
def patchOf (up : Bool) (u v c d : ℤ) : Patch := ⟨up, fun j => ⟨if j < c then v + 1 else u, 1⟩, fun j => ⟨if j ≤ d then v else u - 1, 1⟩⟩

end RangeLIS.Curve
