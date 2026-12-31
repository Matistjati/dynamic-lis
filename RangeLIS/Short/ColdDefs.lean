import RangeLIS.Short.ColdPick
import RangeLIS.Short.AlongOneColumn
import RangeLIS.Short.OldRowWorld
import RangeLIS.Short.ContactsDefs

/-!
# The short proof, §12.6: the desk (D2), (D3), and the programs of lem:cold-desk

**Paper:** `sec:calculation` (the desk), `lem:cold-desk`.

| text | here |
|---|---|
| (D2), an ordinary term: "for each name `i` a live maximum for `F_i + T` on `Ξ × Z`" | `OldRow.Old`, the old state that `lem_along` and `old_row` ask for: a live maximum for every name (`live`), its first version (`start`), and direct reads |
| (D2), a layer: "two live maxima …, one for `w_i` with the pivots as columns, and one for `g_i` with the pivots as rows" | `LayerDesk.one`, `LayerDesk.two` |
| (D3): "the two structures of lem:one-column for the columns `c₀` and `c₁`" | `LayerDesk.lo`, `LayerDesk.hi`: the questions `pick` of `oneColT` |
| the kept rows: "only the sites `x` for which `x+1` is the height of a point of the span, and the last site" | the list `rows`, in the words `RowsOf` (contract: `TermView.rows`, `Fresh.rows`); `edgesOf` |
| "A live maximum that has never been changed is not stored; it is started when it is used." | `start` is a program for each name, and `coldOrdT`, `coldLayerT` do not run it |
| a layer without pivots | `blankDesk`: there is nothing to ask |

The sweep (`Sweep*.lean`) makes desks of the same shape.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open WaveLIS (Point)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Sel (Tree Two Frame Frame2 shortSrc legSrc)
open OldRow (Old)
open Pass (Term mx)

/-- **What a desk has for one layer.** -/
structure LayerDesk (τ σ : Type) where
  one : Old τ
  two : Old σ
  lo : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)
  hi : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)

/-- `w_i(p)` of eq:two-products. -/
def firstMax (t : Term) (F A : Mat) : Mat := fun i p => mx t.X₀ t.X₁ fun x => F i x + A x p

/-- **The desk of a layer is right** for the family `F` on the names `i₀ … i₁` and for the extended legs `A`, `C`, each service for at most `κ` steps. -/
structure LayerDesk.Good {τ σ : Type} (D : LayerDesk τ σ) (t : Term) (W i₀ i₁ : ℤ) (F A C : Mat) (I₁ : ℤ → τ → (ℤ → ℤ) → Prop) (I₂ : ℤ → σ → (ℤ → ℤ) → Prop) (κ : ℕ) : Prop where
  one : D.one.Good t.X₀ t.X₁ 1 W i₀ i₁ F A I₁ κ
  two : D.two.Good 1 W t.C₀ t.C₁ i₀ i₁ (firstMax t F A) C I₂ κ
  lo : ∀ x, t.Site x → Picks (D.lo x) (fun p => A x p + C p t.C₀) κ 1 W
  hi : ∀ x, t.Site x → Picks (D.hi x) (fun p => A x p + C p t.C₁) κ 1 W

/-! ### What is given -/

/-- The kept rows of the sites `X₀ … X₁` for the points `Z`. -/
def RowsOf (Z : List Point) (X₀ X₁ : ℤ) (rows : List ℤ) : Prop :=
  rows.Pairwise (· < ·) ∧ ∀ x, x ∈ rows ↔ (X₀ ≤ x ∧ x ≤ X₁) ∧ (x = X₁ ∨ ∃ c ∈ Z, c.2 = x + 1)

/-- The points of the span of a term; their number is `m_*`. -/
def coldSpan (Z : List Point) (t : Term) : List Point := Z.filter fun c => decide (t.X₀ < c.2 ∧ c.2 ≤ t.C₁)

/-- A family of profiles, def:calculation (ii), (iii): ordered; "profiles grow by at most `Ω` from a height to the next and do not fall". -/
structure Profiles (i₀ i₁ X₀ X₁ Ω : ℤ) (F : Mat) : Prop where
  ord : Rising (full i₀ i₁ X₀ X₁) F
  grow : ∀ i x, i₀ ≤ i → i ≤ i₁ → X₀ ≤ x → x < X₁ → F i x ≤ F i (x + 1) ∧ F i (x + 1) ≤ F i x + Ω

/-! ### Programs -/

/-- The heights where a new run of rows begins. -/
def edgesOf : List ℤ → Steps (List ℤ)
  | x :: y :: R => do
    tick
    let r ← edgesOf (y :: R)
    return (x + 1) :: r
  | _ => do tick; return []

/-- The live maxima with sites as rows, from the best rows for the first weights; `2 ^ d` is more than the number of sites. -/
def siteOld (pick : Pick) (d : ℕ) (X₀ X₁ c₀ c₁ : ℤ) (f a : Entry) : Old (Vec × Sw) where
  live i := lineSolver pick ⟨i, i, X₀, X₁, c₀, c₁, d⟩ f a .nil i X₀ X₁ c₀ c₁
  start _ := lineStart X₀ X₁
  F := f
  S := a

/-- **lem:cold-desk (a)**: `f` reads the profiles, `a` the extended transfer. -/
def coldOrdT (d : ℕ) (t : Term) (i₀ i₁ : ℤ) (rows : List ℤ) (f a : Entry) : Steps (Old (Vec × Sw)) := do
  let es ← edgesOf rows
  let S := shortSrc f (fun _ => return t.X₀) a t.C₀
  let B : Frame := ⟨i₀, i₁, t.X₀, t.X₁, t.C₁⟩
  let T ← Tree.build S B es
  return siteOld (steepPickT (fun i z s s' => T.read S B i z s s') (fun z => return z) f a) d t.X₀ t.X₁ t.C₀ t.C₁ f a

/-- The first maximum `w_i(p)`, computed from a selector. -/
def coldFirstT (pick : Pick) (t : Term) (f a : Entry) : Entry := fun i p => do
  let r ← pick i p t.X₀ t.X₁
  scoreT f a i p r.1

/-- The live maxima with pivots as rows. -/
def pivotOld (pick₂ : ℤ → Pick₂) (w c : Entry) (W C₀ C₁ : ℤ) : Old BelowHalf.Dual.Roots where
  live i := live (soloBase (pick₂ i) (w i) c 1 W C₀ C₁) c
  start i := BelowHalf.Dual.start (soloBase (pick₂ i) (w i) c 1 W C₀ C₁)
  F := w
  S := c

/-- A solver that is never asked. -/
def blankOld {τ : Type} (s : τ) : Old τ where
  live _ := ⟨fun _ _ => return (0, 0, 0), fun s _ _ _ => return s⟩
  start _ := return s
  F _ _ := return 0
  S _ _ := return 0

/-- The desk of a layer without pivots; `f` reads the profiles. -/
def blankDesk {τ σ : Type} (s : τ) (s' : σ) (f : Entry) : LayerDesk τ σ :=
  ⟨{ blankOld s with F := f }, blankOld s', fun _ _ _ => return (0, 0), fun _ _ _ => return (0, 0)⟩

/-- **lem:cold-desk (b)**, for a layer with the pivots `1 … W` of the heights `h p`; `a`, `c` read the extended legs. -/
def coldLayerT (d : ℕ) (t : Term) (i₀ i₁ W : ℤ) (rows : List ℤ) (h : ℤ → Steps ℤ) (f a c : Entry) : Steps (LayerDesk (Vec × Sw) BelowHalf.Dual.Roots) :=
  if W < 1 then do
    let v ← Vec.start 0 0
    let R ← BelowHalf.Dual.start (soloBase (fun _ _ _ => return (0, 0)) (fun _ => return 0) c 1 1 0 0)
    return blankDesk (v, .nil) R f
  else do
    let es ← edgesOf rows
    let S := legSrc f (fun _ => return t.X₀) a c h 1 W t.C₀
    let B : Frame2 := ⟨i₀, i₁, t.X₀, t.X₁, 1, W, t.C₁⟩
    let T ← Two.build S B es
    let pick := steepPickT (fun i p s s' => T.one.read S.src1 B.one i p s s') h f a
    let w := coldFirstT pick t f a
    let U ← buildCol a (fun p => c p t.C₀) t.X₀ t.X₁ 1 W t.C₀
    let V ← buildCol a (fun p => c p t.C₁) t.X₀ t.X₁ 1 W t.C₁
    return ⟨siteOld pick d t.X₀ t.X₁ 1 W f a, pivotOld (fun i => pivotPickT (fun j q q' => T.two.read (S.src2 B T.one) B.two i j q q') h (w i) c) w c W t.C₀ t.C₁,
      pickCol a (fun p => c p t.C₀) t.X₀ t.X₁ 1 W t.C₀ U, pickCol a (fun p => c p t.C₁) t.X₀ t.X₁ 1 W t.C₁ V⟩

end RangeLIS.Short
