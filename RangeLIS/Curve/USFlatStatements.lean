import RangeLIS.Curve.USFlatDefs
import RangeLIS.Curve.TRawStatements

/-!
# A flat term through its life: the statements

**Paper:** `lem:joint`, `lem:layer-solvers`.

`FlatFacts`, `FlatNames`: what the interface gives for the matrix and for the weights.  `FlatVer.Is`, `Flat.Is`: the invariant, in the form of `Cell.Is` (`USCell.lean`).  `FlatPickGood`, `FlatSideGood`: the contracts of the selector and of the searches.

Here are only definitions.  The proofs: `UFPick.lean` (the selector), `UFLife.lean` (waiting, birth, a new reference, a new family), `UFSide.lean` (the searches).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (unitsOf)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price)

/-- The matrix `M` on `x ≤ j`, continued with the slope `L`. -/
def beyond (L : ℤ) (M : Mat) : Mat := fun x j => if x ≤ j then M x j else -L * (x - j)

/-- The pairs `x ≤ j` of the slab. -/
def Slab.half (X : Slab) : Shape := One.half ⟨X.x₀, X.x₁, X.p₀, X.p₁⟩

/-- **The matrix of a flat term at one date**: `Z` are the points in its span `(x₀, p₁]`, in the order of the slots of the slab `(a, b]`; `M` has the raw scores. -/
structure FlatFacts (X : Slab) (a b : ℤ) (Z : List Point) (M : Mat) (n : ℕ) : Prop where
  slab : X.Good n
  box : X.x₀ ≤ X.p₀ ∧ X.x₁ ≤ X.p₁
  width : a ≤ b
  points : Pts Z a b X.x₀ X.p₁ ∧ Z.length ≤ n
  score : ∀ x j, (Slab.half X).Feas x j → M x j = score Z (a, x) (b, j)

/-- **The weights of a flat term**, zero at the first site; `lo`: the clips inside the term (`termClip`). -/
structure FlatNames (X : Slab) (g : Mat) (lo : ℤ → ℤ) (Λ ext : ℤ) (n : ℕ) : Prop where
  rising : Rising X.left g
  bent : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → Bent X.x₀ X.x₁ (lo i) Λ ext n (g i)
  mono : ∀ i k, X.i₀ ≤ i → i ≤ k → k ≤ X.i₁ → lo i ≤ lo k

/-- What a new reference costs (`Renews` in `ITerms.lean`). -/
def flatNeed (X : Slab) (Z : List Point) (M : Mat) : ℕ := if X.x₁ ≤ X.p₀ then (M X.x₀ X.p₁).toNat else Z.length

/-- **The selector of a flat term**, on all pairs of the box. -/
def FlatPickGood (P : Price) : Prop := ∀ (n κ : ℕ) (X : Slab) (a b Λ ext : ℤ) (Z : List Point) (M g : Mat) (lo : ℤ → ℤ) (f r : Entry) (low : ℤ → Steps ℤ) (pts : Steps (List Point)),
  FlatFacts X a b Z M n → FlatNames X g lo Λ ext n → f.Reads X.left g κ → r.Reads (Slab.half X) M κ → (∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) → (¬ X.x₁ ≤ X.p₀ → pts.val = Z ∧ pts.cost ≤ κ * (Z.length + 1)) →
  let C := flatPickT X f low r pts
  C.val.Good X g (beyond ext M) (P.unit n κ) ∧ C.cost ≤ P.unit n κ * (flatNeed X Z M + 1)

/-! ### The invariant -/

/-- **The version `x` is right** for the weights `g` (zero at the first site) and the raw scores `M` at its reference. -/
structure FlatVer.Is (x : FlatVer) (X : Slab) (ext : ℤ) (g M : Mat) (n κ : ℕ) : Prop where
  axes : x.X = X
  read : x.a.Reads X.right (beyond ext M) κ
  own : ∃ f₀, X.Good n ∧ x.pick.Good X f₀ (beyond ext M) κ ∧ Rising X.left f₀ ∧ Rising X.right (beyond ext M) ∧ Rising X.left g ∧ x.J.Is x.pick X f₀ (beyond ext M) g (beyond ext M) X.x₀ X.x₁

/-- **A flat term is right on the keys `a … b`**: the version at the key `k` has the weights `Φ k` and a reference `v` with `V k v`; `Sc v`: the raw scores at the date `v`. -/
def Flat.Is (c : Flat) (X : Slab) (ext : ℤ) (Φ Sc : ℕ → Mat) (V : ℕ → ℕ → Prop) (a b N n κ : ℕ) : Prop := KeyLine N c.L a b fun k x => V k x.v ∧ x.Is X ext (Φ k) (Sc x.v) n κ

/-! ### What the term offers -/

/-- **A right version gives the searches of the term**: `f` is the family itself, `M` the raw scores at the reference, `R` the same on `x ≤ j`, `M'` those at the date in question. -/
def FlatSideGood (P : Price) : Prop := ∀ (n κ κ' w m : ℕ) (x : FlatVer) (X : Slab) (ext : ℤ) (f M R M' : Mat) (rf : Entry) (Q : Screen) (Name : ℤ → Prop), x.Is X ext (rooted X.x₀ f) M n κ → rf.Reads X.left f κ →
  (∀ p j, (Slab.half X).Feas p j → R p j = M p j) → (∀ i, Name i → X.i₀ ≤ i ∧ i ≤ X.i₁) → P.unit n κ ≤ κ' →
  Q.Good (Slab.half X) (fun p j => M' p j - R p j) κ' w w → (∃ c ≤ w, c ≤ m ∧ Path (Slab.half X) c R M') → (ownSide x.pick x.X rf x.a x.J Q).Good (Slab.half X) Name f R M' κ' w m

end RangeLIS.Curve.Quest
