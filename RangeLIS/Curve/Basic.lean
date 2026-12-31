import RangeLIS.BelowHalf.LiveContracts

/-!
# The whole curve: orders, increasing differences, masks, ordered lists, screens (definitions only)

**Paper:** `sec:winners`, `sec:masks`.

Source: the opening paragraphs of H and R.  These words are shared by the files `R*.lean` (R1–R4) and `H*.lean` (H).  No program and no theorem here.

| words of the text | here |
|---|---|
| "All orders are finite integer intervals" | `Meet.Shape`: rows `lo ≤ p < hi`, row `p` has the columns `adm p ≤ j < stop`; `full`: a whole rectangle |
| "increasing differences" (Monge with `≥` on the ordered diagonal) | `Meet.Rising S M`: `M s k + M t j ≤ M s j + M t k` for `s ≤ t`, `j ≤ k`, where the entries exist |
| "A **mask** contains the closed rectangle between any two of its coordinatewise ordered elements", "including feasibility" | `Meet.Boxed A`; with "all members are entries" in `Meet.Edit S M M' A`, which says that `M'` is `M` plus one on the mask `A` |
| "a sequence … Each of its `k` steps adds one sign of a unit on a mask" | `Path S k M M'` |
| "a sum of at most `k` signed unit masks" (no order, no matrices in between) | `Masks S k D` |
| "a list of boxes, each last corner at most the next first corner on both axes" | `Ordered L`, for `Box.In S` boxes: not empty, all entries exist |
| "A screen … returns a certified constant of a stated difference on each box or flags the box" | `Screen.test`: `some c` or `none`; `Screen.Good.test` |
| "ordered points" | `Screen.points`, `Screen.Good.points` |
| "`k` signed unit intervals" | a list of `(up, v, w)`: one more (`up`) or one less on `v … w`; `total` is their sum |
| "run" | `Runs`: adjacent nonempty intervals with their values, neighbours have different values |

**Price of a screen.**  On `m` boxes or points it costs at most `κ (m + 1) + ρ`, and at most `φ` boxes are flagged.  In the text `κ` is a power of `log (n + 2)`, `φ` is `≲ 1 + k` (or `≲ 1 + k + P`) and `ρ` is `≲ k` or `≲ k + P`.  All results keep the three numbers.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins)
open RangeLIS.BelowHalf.Store (Splits)

/-! ### Rectangles of indices -/

/-- The rows `r₀ … r₁` and the columns `c₀ … c₁`, with all entries. -/
def full (r₀ r₁ c₀ c₁ : ℤ) : Shape := ⟨r₀, r₁ + 1, c₁ + 1, fun _ => c₀⟩

/-- The transposed matrix. -/
def flip (M : Mat) : Mat := fun j p => M p j

/-- The rows `r₁ … r₂` and the columns `c₁ … c₂`; all ends included. A point and a line are boxes. -/
structure Box where
  r₁ : ℤ
  r₂ : ℤ
  c₁ : ℤ
  c₂ : ℤ

/-- The entry `(p, j)` is in the box. -/
def Box.Has (b : Box) (p j : ℤ) : Prop := (b.r₁ ≤ p ∧ p ≤ b.r₂) ∧ b.c₁ ≤ j ∧ j ≤ b.c₂

/-- The box is not empty and all its entries exist. -/
def Box.In (S : Shape) (b : Box) : Prop := (b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) ∧ ∀ p j, b.Has p j → S.Feas p j

/-- Rows and columns exchanged. -/
def Box.flip (b : Box) : Box := ⟨b.c₁, b.c₂, b.r₁, b.r₂⟩

/-- **An ordered list of boxes**: "each last corner at most the next first corner on both axes".  Said for any two boxes of the list, which is the same for boxes that are not empty. -/
def Ordered (L : List Box) : Prop := L.Pairwise fun a b => a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁

/-- An ordered list of points. -/
def OrderedPts (L : List (ℤ × ℤ)) : Prop := L.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- `D` has one value on the box. -/
def Flat (D : Mat) (b : Box) : Prop := ∃ c, ∀ p j, b.Has p j → D p j = c

/-! ### Changes by one on masks -/

/-- `M'` is `M` with one added on a mask, or with one taken away on a mask. -/
def OneStep (S : Shape) (M M' : Mat) : Prop := ∃ A, Edit S M M' A ∨ Edit S M' M A

/-- **`M'` comes from `M` by `k` signed unit mask steps, and every matrix on the way has increasing differences**, the first and the last one included.  No program gets this sequence as an input. -/
inductive Path (S : Shape) : ℕ → Mat → Mat → Prop
  | refl {M : Mat} : Rising S M → Path S 0 M M
  | step {k : ℕ} {M M' M'' : Mat} : Path S k M M' → OneStep S M' M'' → Rising S M'' → Path S (k + 1) M M''

/-- **`D` is a sum of `k` signed unit masks** on the entries of `S`. -/
inductive Masks (S : Shape) : ℕ → Mat → Prop
  | zero {D : Mat} : (∀ p j, S.Feas p j → D p j = 0) → Masks S 0 D
  | step {k : ℕ} {D D' : Mat} : Masks S k D → OneStep S D D' → Masks S (k + 1) D'

/-- The sum of signed unit intervals `(up, v, w)` at `p`. -/
def total (ws : List (Bool × ℤ × ℤ)) (p : ℤ) : ℤ := (ws.map fun w => if w.2.1 ≤ p ∧ p ≤ w.2.2 then BelowHalf.Dual.sign w.1 else 0).sum

/-! ### Runs and variation -/

/-- A piece of a list of runs: first and last place, value. -/
abbrev Piece := ℤ × ℤ × ℤ

/-- **All runs of `g` on `lo … hi`**, in order: adjacent intervals that are not empty, each with the value of `g` on it (`Splits`), and neighbours have different values. -/
def Runs (g : ℤ → ℤ) (lo hi : ℤ) (L : List Piece) : Prop := Splits g hi lo L ∧ L.IsChain fun a b => a.2.2 ≠ b.2.2

/-- The internal variation of `g` on `l … h`: the sum of the absolute jumps between neighbours. -/
def vary (g : ℤ → ℤ) (l h : ℤ) : ℕ := ∑ p ∈ Finset.Ico l h, (g (p + 1) - g p).natAbs

/-! ### Screens and ordered points -/

/-- Two operations on a difference `D` of two matrices: exact values at an ordered list of points, and a screen of an ordered list of boxes, which returns `some c` ("certified constant `c`") or `none` ("flagged") for each box.  How they work is left open. -/
structure Screen where
  points : List (ℤ × ℤ) → Steps (List ℤ)
  test : List Box → Steps (List (Option ℤ))

/-- The two operations are right for `D` on `S`, at the price `κ (m + 1) + ρ` on `m` points or boxes, and at most `φ` boxes of one list are flagged. -/
structure Screen.Good (Q : Screen) (S : Shape) (D : Mat) (κ φ ρ : ℕ) : Prop where
  points : ∀ L : List (ℤ × ℤ), (∀ x ∈ L, S.Feas x.1 x.2) → OrderedPts L →
    (Q.points L).val = L.map (fun x => D x.1 x.2) ∧ (Q.points L).cost ≤ κ * (L.length + 1) + ρ
  test : ∀ L : List Box, (∀ b ∈ L, b.In S) → Ordered L →
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ p j, b.Has p j → D p j = c) L (Q.test L).val ∧
      (Q.test L).val.countP Option.isNone ≤ φ ∧ (Q.test L).cost ≤ κ * (L.length + 1) + ρ

end RangeLIS.Curve
