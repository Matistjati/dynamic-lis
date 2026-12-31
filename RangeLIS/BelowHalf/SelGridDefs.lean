module

public import RangeLIS.BelowHalf.SelContracts
public import RangeLIS.BelowHalf.StoreUse
public import RangeLIS.CubeOuter.CutTails

/-!
# Part 4, the shared cold selector: the three matrices of the grid (definitions only)

A grid of points `Z` in the columns `(a, b]`, names with weights `F` that do not decrease from site to site.

* **Short rows** (`ShortSel`): sites are heights `s0 … s1`, arguments the heights `v … x1`, the entry is `H(z, x)`. New runs begin at the heights of the
  points (`edges`). Price: one for each point.
* **Legs** (`LegSel`): sites to marks, `A(z, p)`, and marks to terminals, `B(p, x)`. Marks go northwest with their number. The first matrix has the same runs, in
  the second every mark is a run. Price: one for each point and one for each mark. `throughMat` is the product, the best way through a mark.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord WaveLIS
open DynLIS.CubeOuter (Price)
open DynLIS.CubeOuter.O2 (byKey)
open DynLIS.CubeBlock.K3 (first)

/-! ### Programs -/

/-- The heights of the points in `s0 + 1 … s1`, increasing. -/
def edges (s0 s1 : ℤ) (Z : List Point) : Steps (List ℤ) := do
  let W ← filterL (fun z => decide (s0 < z.2 ∧ z.2 ≤ s1)) Z
  let m ← lenL W
  let K ← ofPair (msort byKey m W)
  mapL Prod.snd K

/-- The readers for short rows; `v` is the first terminal, `H` reads the scores. -/
def shortSrc (b : ℤ → ℤ → Steps ℤ) (low : ℤ → Steps ℤ) (H : ℤ → ℤ → Steps ℤ) (v : ℤ) : Src := ⟨b, low, H, fun z => return max v z⟩

/-- The selector of a short term. -/
def buildShort (S : Src) (B : Frame) (Z : List Point) : Steps Tree := do
  let es ← edges B.s0 B.s1 Z
  Tree.build S B es

/-- The readers for a layer; `h p` is the height of the mark `p`. -/
def legSrc (b : ℤ → ℤ → Steps ℤ) (low : ℤ → Steps ℤ) (A M : ℤ → ℤ → Steps ℤ) (h : ℤ → Steps ℤ) (p0 p1 v : ℤ) : Layer where
  b := b
  low := low
  A := A
  up z := first p0 p1 fun p => do
    let y ← h p
    return decide (z ≤ y)
  M := M
  adm p := do
    let y ← h p
    return max v y

/-- The selectors of a layer. -/
def buildLegs (L : Layer) (B : Frame2) (Z : List Point) : Steps Two := do
  let es ← edges B.s0 B.s1 Z
  Two.build L B es

/-! ### Statements -/

/-- The names: `F` is there for the sites from `lo i` on, and does not decrease there. -/
structure Names (n0 n1 s0 s1 : ℤ) (F : PMat) (lo : ℤ → ℤ) : Prop where
  ok : ∀ i z, F.ok i z ↔ (n0 ≤ i ∧ i ≤ n1) ∧ (s0 ≤ z ∧ z ≤ s1) ∧ lo i ≤ z
  mono : ∀ i k, n0 ≤ i → i ≤ k → k ≤ n1 → lo i ≤ lo k
  inc : F.Inc
  rise : ∀ i z, F.ok i z → F.ok i (z + 1) → F.val i z ≤ F.val i (z + 1)

/-- The readers of the weights are right. -/
def NameReads (b : ℤ → ℤ → Steps ℤ) (low : ℤ → Steps ℤ) (κ : ℕ) (n0 n1 : ℤ) (F : PMat) (lo : ℤ → ℤ) : Prop :=
  (∀ i z, F.ok i z → (b i z).val = F.val i z ∧ (b i z).cost ≤ κ) ∧ ∀ i, n0 ≤ i → i ≤ n1 → (low i).val = lo i ∧ (low i).cost ≤ κ

/-- The reader `R` is right for the entries of `M`. -/
def MatReads (R : ℤ → ℤ → Steps ℤ) (κ : ℕ) (M : PMat) : Prop := ∀ z x, M.ok z x → (R z x).val = M.val z x ∧ (R z x).cost ≤ κ

/-- **Short rows.** -/
def ShortSel (P : Price) : Prop := ∀ (n κ : ℕ) (Z : List Point) (a b v : ℤ) (B : Frame) (F : PMat) (lo : ℤ → ℤ) (wt : ℤ → ℤ → Steps ℤ) (low : ℤ → Steps ℤ)
    (H : ℤ → ℤ → Steps ℤ), Sorted Z → (Z.map Prod.snd).Nodup → a ≤ b → Z.length ≤ n → Fits B (max v) n → Names B.n0 B.n1 B.s0 B.s1 F lo →
  NameReads wt low κ B.n0 B.n1 F lo → MatReads H κ (Store.part Z a b B.s0 B.s1 v B.x1) → let S := shortSrc wt low H v; let T := buildShort S B Z
    T.cost ≤ P.unit n κ * (Z.length + 1) ∧ Right S B T.val F (Store.part Z a b B.s0 B.s1 v B.x1) (P.unit n κ)

/-- Sites to marks. -/
def legA (Z : List Point) (a s0 s1 p0 p1 : ℤ) (mk : ℤ → Point) : PMat :=
  gridMat Z (fun z => s0 ≤ z ∧ z ≤ s1) (fun p => p0 ≤ p ∧ p ≤ p1) (fun z => (a, z)) mk

/-- Marks to terminals. -/
def legB (Z : List Point) (b p0 p1 v x1 : ℤ) (mk : ℤ → Point) : PMat :=
  gridMat Z (fun p => p0 ≤ p ∧ p ≤ p1) (fun x => v ≤ x ∧ x ≤ x1) mk fun x => (b, x)

/-- The marks are in the columns `a … b` and go northwest. -/
structure Marks (a b p0 p1 : ℤ) (mk : ℤ → Point) : Prop where
  col : ∀ p, p0 ≤ p → p ≤ p1 → a ≤ (mk p).1 ∧ (mk p).1 ≤ b
  nw : Northwest (fun p => p0 ≤ p ∧ p ≤ p1) mk

/-- **Both legs of a layer.** `D(z, x)` is the best way from the site `z` through a mark to `x`; the last line has the extreme sites. -/
def LegSel (P : Price) : Prop := ∀ (n κ : ℕ) (Z : List Point) (a b v : ℤ) (B : Frame2) (mk : ℤ → Point) (F : PMat) (lo : ℤ → ℤ) (wt : ℤ → ℤ → Steps ℤ)
    (low : ℤ → Steps ℤ) (RA RB : ℤ → ℤ → Steps ℤ) (h : ℤ → Steps ℤ), Sorted Z → (Z.map Prod.snd).Nodup → Z.length ≤ n → Marks a b B.p0 B.p1 mk →
  (B.n1 - B.n0 ≤ n ∧ (B.s0 ≤ B.s1 ∧ B.s1 - B.s0 ≤ n) ∧ (B.p0 ≤ B.p1 ∧ B.p1 - B.p0 ≤ n) ∧ B.x1 - v ≤ n) → Names B.n0 B.n1 B.s0 B.s1 F lo →
  NameReads wt low κ B.n0 B.n1 F lo → MatReads RA κ (legA Z a B.s0 B.s1 B.p0 B.p1 mk) → MatReads RB κ (legB Z b B.p0 B.p1 v B.x1 mk) →
  (∀ p, B.p0 ≤ p → p ≤ B.p1 → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) → ∀ C D, IsProd F (legA Z a B.s0 B.s1 B.p0 B.p1 mk) C →
  IsProd (legA Z a B.s0 B.s1 B.p0 B.p1 mk) (legB Z b B.p0 B.p1 v B.x1 mk) D → let L := legSrc wt low RA RB h B.p0 B.p1 v; let T := buildLegs L B Z
    T.cost ≤ P.unit n κ * (Z.length + (B.p1 - B.p0).toNat + 1) ∧
    (Right L.src1 B.one T.val.one F (legA Z a B.s0 B.s1 B.p0 B.p1 mk) (P.unit n κ) ∧
      Right (L.src2 B T.val.one) B.two T.val.two C (legB Z b B.p0 B.p1 v B.x1 mk) (P.unit n κ)) ∧
    ∀ i x, B.n0 ≤ i → i ≤ B.n1 → x ≤ B.x1 → IsAnswer (offer F D i) x (T.val.sites L B i x).val ∧ (T.val.sites L B i x).cost ≤ P.unit n κ

end RangeLIS.BelowHalf.Sel
