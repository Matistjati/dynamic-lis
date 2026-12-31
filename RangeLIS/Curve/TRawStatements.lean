import RangeLIS.Curve.TRawDefs
import RangeLIS.Curve.TEndPick
import RangeLIS.Curve.RBirthStatements

/-!
# T1, static raw scores: the statements (contracts)

**Paper:** `lem:static-index`.

| text | here |
|---|---|
| "admits a static transfer `T(x,z)` for all `d ≤ x ≤ z ≤ e` with direct reads and preparation `≲ 1+m`"; "an arbitrary terminal slot cut" | `StaticGood` |
| "Also build the R1 description of `T`, extended by zero to `x>z`, in the same bound." | `TriangleGood` |
| "One can subtract two such descriptions even with distinct occupied heights." (T4: "form one R1 index of its retirement minus birth difference") | `ChangeGood` |
| "For a signed difference after `k` events the zero extension beyond feasibility is still a sum of `k` signed masks." | `loss_masks` |
| "On a fixed crossing rectangle … a direct raw oracle … length … at most `V`, build its R1 description … for `≲ 1+V`"; "There is no charge linear in the number of inputs." | `CrossGood`, for any matrix with the properties `Crossing`; `transfer_crossing` for the grid |
| "and a shared restricted solver on any ordered nondecreasing input family"; "The least tie"; "clips eliminating all rows" (`none`) | `CrossSelGood` |
| "For a small whole triangle …" | `TriangleSelGood` |
| T3: "for `≲ 1+m+r` per layer, a raw restricted solver for that endpoint `v`" | `FixedGood`: the hypothesis `Fixed.Good` of T3 |

`P.unit n κ = c · lg n ^ e · (κ + 1)`.  In `StaticGood` the number `n` bounds the number of points only.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Sel (Frame Marks Names NameReads Right)
open RangeLIS.BelowHalf.Ord (PMat)
open DynLIS.CubeOuter (Price lg)

/-! ### The transfer -/

/-- "`m` points of heights in `(d, e]`", in the order of their slots, in the slab `(a, b]`; one point in a slot and at a height. -/
structure Pts (Z : List Point) (a b d e : ℤ) : Prop where
  sorted : Sorted Z
  keys : (Z.map Prod.snd).Nodup
  inside : ∀ c ∈ Z, (a < c.1 ∧ c.1 ≤ b) ∧ d < c.2 ∧ c.2 ≤ e

/-- `T(x, z)`, "extended by zero to `x > z`". -/
def trans (Z : List Point) (a b : ℤ) : Mat := fun x z => if x ≤ z then score Z (a, x) (b, z) else 0

/-- **The static transfer**; `s`: any last slot. -/
def StaticGood (P : Price) : Prop := ∀ (n : ℕ) (Z : List Point) (a b d e : ℤ), Pts Z a b d e → Z.length ≤ n → let A := transferT Z
  A.cost ≤ P.unit n 0 * (Z.length + 1) ∧
    ∀ x s z, x ≤ z → a ≤ s → (A.val.readT x s z).val = score Z (a, x) (s, z) ∧ (A.val.readT x s z).cost ≤ P.unit n 0

/-- The members of a list of rectangles are not empty. -/
def Rects (L : List Rect) : Prop := ∀ x ∈ L, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂

/-- **The description of the triangle by signed rectangles.** -/
def TriangleGood (P : Price) : Prop := ∀ (n : ℕ) (Z : List Point) (a b d e : ℤ), Pts Z a b d e → a ≤ b → d ≤ e → e - d ≤ n → Z.length ≤ n → let r := triangleT Z b d e
  r.val.1 = (transferT Z).val ∧ Rects r.val.2 ∧ r.val.2.length ≤ 2 * Z.length + 1 ∧
    (∀ x z, (full d e d e).Feas x z → rectSum r.val.2 x z = trans Z a b x z) ∧ r.cost ≤ P.unit n 0 * (Z.length + 1)

/-- **The difference of two dates**: an exact test on every rectangle of `[d, e]²`, "including the first edges" and the pairs `x > z`. -/
def ChangeGood (P : Price) : Prop := ∀ (n : ℕ) (Z Z' : List Point) (a b d e : ℤ), Pts Z a b d e → Pts Z' a b d e → a ≤ b → d ≤ e → e - d ≤ n → Z.length ≤ n → Z'.length ≤ n →
  let r := changeT d e (triangleT Z' b d e).val.2 (triangleT Z b d e).val.2
  Exact r.val.testT (full d e d e) (fun x z => trans Z' a b x z - trans Z a b x z) (P.unit n 0) ∧ r.cost ≤ P.unit n 0 * (Z.length + Z'.length + 1)

/-- `k` events change the transfer, with its zeros, by `k` signed masks. -/
def LossMasks : Prop := ∀ (c : ℕ) (Z Z' : List Point) (a b d e : ℤ), a ≤ b → Dates c Z Z' → Masks (full d e d e) c fun x z => trans Z' a b x z - trans Z a b x z

/-! ### A crossing -/

/-- The scores on `X × Z`: unit steps, down in `x` and up in `z`, increasing differences, and "the length on its span is at most `V`". -/
structure Crossing (T : Mat) (x₀ x₁ z₀ z₁ : ℤ) (V : ℕ) : Prop where
  some : x₀ ≤ x₁ ∧ z₀ ≤ z₁
  rises : Rising (full x₀ x₁ z₀ z₁) T
  down : ∀ x z, x₀ ≤ x → x < x₁ → z₀ ≤ z → z ≤ z₁ → T (x + 1) z ≤ T x z ∧ T x z ≤ T (x + 1) z + 1
  up : ∀ x z, x₀ ≤ x → x ≤ x₁ → z₀ ≤ z → z < z₁ → T x z ≤ T x (z + 1) ∧ T x (z + 1) ≤ T x z + 1
  pos : 0 ≤ T x₁ z₀
  top : T x₀ z₁ ≤ V

/-- "`max X ≤ min Z`": the transfer of a slab on a crossing. -/
def TransferCrossing : Prop := ∀ (Z : List Point) (a b x₀ x₁ z₀ z₁ : ℤ) (V : ℕ), Sorted Z → (Z.map Prod.snd).Nodup → a ≤ b → x₀ ≤ x₁ → x₁ ≤ z₀ → z₀ ≤ z₁ → score Z (a, x₀) (b, z₁) ≤ V →
  Crossing (trans Z a b) x₀ x₁ z₀ z₁ V

/-- **The description of a crossing from a direct oracle**, and the beginnings `xs` of the runs of tied rows. -/
def CrossGood (P : Price) : Prop := ∀ (n κ V : ℕ) (T : Mat) (read : Entry) (x₀ x₁ z₀ z₁ : ℤ), Crossing T x₀ x₁ z₀ z₁ V → x₁ - x₀ ≤ n → z₁ - z₀ ≤ n → read.Reads (full x₀ x₁ z₀ z₁) T κ →
  let r := crossT read x₀ x₁ z₀ z₁
  Rects r.val.2 ∧ r.val.2.length ≤ 2 * V + 1 ∧ (∀ x z, (full x₀ x₁ z₀ z₁).Feas x z → rectSum r.val.2 x z = T x z) ∧
    (r.val.1.length ≤ V ∧ r.val.1.Pairwise (· < ·) ∧ ∀ x, x ∈ r.val.1 ↔ (x₀ < x ∧ x ≤ x₁) ∧ T x z₀ ≠ T (x - 1) z₀) ∧ r.cost ≤ P.unit n κ * (V + 1)

/-- The matrix of a crossing with its domain. -/
def crossMat (T : Mat) (x₀ x₁ z₀ z₁ : ℤ) : PMat := ⟨fun x z => (x₀ ≤ x ∧ x ≤ x₁) ∧ z₀ ≤ z ∧ z ≤ z₁, T⟩

/-- **The shared restricted solver of a crossing** for the inputs `F i x`, `lo i ≤ x`: `Right` gives for every input, terminal and interval of starts the maximum with its first and last place, and `none` exactly if no start is left. -/
def CrossSelGood (P : Price) : Prop := ∀ (n κ V : ℕ) (T : Mat) (read f : Entry) (low : ℤ → Steps ℤ) (F : PMat) (lo : ℤ → ℤ) (i₀ i₁ x₀ x₁ z₀ z₁ : ℤ), Crossing T x₀ x₁ z₀ z₁ V →
  i₁ - i₀ ≤ n → x₁ - x₀ ≤ n → z₁ - z₀ ≤ n → Names i₀ i₁ x₀ x₁ F lo → NameReads f low κ i₀ i₁ F lo → read.Reads (full x₀ x₁ z₀ z₁) T κ →
  let S := crossSelT f low read i₀ i₁ x₀ x₁ z₀ z₁ (crossT read x₀ x₁ z₀ z₁).val.1
  Right (crossSrc f low read z₀) ⟨i₀, i₁, x₀, x₁, z₁⟩ S.val F (crossMat T x₀ x₁ z₀ z₁) (P.unit n κ) ∧ S.cost ≤ P.unit n κ * (V + 1)

/-- "For a small whole triangle one can instead use the occupied heights for row compression at cost `≲ 1+m`": the shared solver of short rows (paper 2) with the reads of `transferT`; starts `B.s0 … B.s1`, terminals `v … B.x1`. -/
def TriangleSelGood (P : Price) : Prop := ∀ (n κ : ℕ) (Z : List Point) (a b d e v : ℤ) (B : Frame) (F : PMat) (lo : ℤ → ℤ) (f : Entry) (low : ℤ → Steps ℤ), Pts Z a b d e → a ≤ b → Z.length ≤ n →
  RangeLIS.BelowHalf.Sel.Fits B (max v) n → Names B.n0 B.n1 B.s0 B.s1 F lo → NameReads f low κ B.n0 B.n1 F lo → let A := (transferT Z).val
  let S := RangeLIS.BelowHalf.Sel.shortSrc f low (fun x z => A.readT x b z) v; let T := RangeLIS.BelowHalf.Sel.buildShort S B Z
    T.cost ≤ P.unit n κ * (Z.length + 1) ∧ Right S B T.val F (RangeLIS.BelowHalf.Store.part Z a b B.s0 B.s1 v B.x1) (P.unit n κ)

/-! ### One layer at one date -/

/-- **The solver of one layer at an endpoint**, for any antichain of pivots with increasing heights, "including one no longer on the current frontier". -/
def FixedGood (P : Price) : Prop := ∀ (n : ℕ) (Z ps : List Point) (a b d e x₀ x₁ z₀ z₁ : ℤ), Pts Z a b d e → 0 < ps.length → (∀ p ∈ ps, (a ≤ p.1 ∧ p.1 ≤ b) ∧ d ≤ p.2 ∧ p.2 ≤ e) →
  ps.Pairwise (fun p q => q.1 < p.1 ∧ p.2 < q.2) → a ≤ b → d ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ e → z₀ ≤ z₁ → z₁ ≤ e → b - a ≤ n → e - d ≤ n → Z.length ≤ n → let L := fixedT a b d e x₀ x₁ z₀ z₁ Z ps; let mk : ℤ → Point := fun p => ps.getD p.toNat (0, 0)
  L.val.p₀ = 0 ∧ L.val.p₁ = (ps.length : ℤ) - 1 ∧
    L.val.Good (fun p => (mk p).2) x₀ x₁ z₀ z₁ (fun x p => score Z (a, x) (mk p)) (fun p j => score Z (mk p) (b, j)) (P.unit n 0) n ∧ L.cost ≤ P.unit n 0 * (Z.length + ps.length + 1)

end RangeLIS.Curve
