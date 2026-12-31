module

public import RangeLIS.CostModel
public import RangeLIS.Transpose
public import RangeLIS.InstanceRun
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log

/-!
# Deterministic range-LIS by corridors: the vocabulary (definitions only)

The statements to prove are in `Corridor/Contracts.lean`.

**Coordinates.** The present cells of the array are sorted by `(A[p], −p)`; the *word* lists their heights `p + 1` in that
order. `T w x z` is the longest increasing subsequence of the heights of `w` in `(x, z]`. `LIS(A[l..r]) = T (wordOf a) l (r + 1)`.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-- Heights (positions counted from 1) in the order of the keys `(value, −position)`. -/
abbrev Word := List ℕ

/-- The word of an array. -/
def wordOf (a : Arr) : Word := (keySort (pts a 0 (a.length - 1))).map fun p => p.1 + 1

/-- The transfer of a word: the longest increasing subsequence of its heights in `(x, z]` (`0` for `z ≤ x`). -/
def T (w : Word) (x z : ℕ) : ℤ :=
  (lis ((w.filter fun h => decide (x < h ∧ h ≤ z)).map fun h : ℕ => (h : ℤ)) : ℤ)

/-- Traversal in the other direction, on the grid `0, …, n`. -/
def flip (n : ℕ) (w : Word) : Word := (w.map fun h => n + 1 - h).reverse

/-- The maximum of `f` on `{lo, …, hi}` (`0` if that is empty). -/
def opt (f : ℕ → ℤ) (lo hi : ℕ) : ℤ :=
  if h : (Finset.Icc lo hi).Nonempty then (Finset.Icc lo hi).sup' h f else 0

/-- `z` is the least maximiser of `f` on `{lo, …, hi}`. -/
def IsLeast (f : ℕ → ℤ) (lo hi z : ℕ) : Prop :=
  (lo ≤ z ∧ z ≤ hi) ∧ (∀ t, lo ≤ t → t ≤ hi → f t ≤ f z) ∧ ∀ t, lo ≤ t → t < z → f t < f z

/-- `z` is the greatest maximiser of `f` on `{lo, …, hi}`. -/
def IsGreatest (f : ℕ → ℤ) (lo hi z : ℕ) : Prop :=
  (lo ≤ z ∧ z ≤ hi) ∧ (∀ t, lo ≤ t → t ≤ hi → f t ≤ f z) ∧ ∀ t, z < t → t ≤ hi → f t < f z

/-- The number of `x` in `[lo, hi)` with `f x ≠ f (x + 1)`. -/
def breaks (f : ℕ → ℤ) (lo hi : ℕ) : ℕ := ((Finset.Ico lo hi).filter fun x => f x ≠ f (x + 1)).card

/-- What the arguments about boxes and paths use of a transfer. -/
structure IsTransfer (A : ℕ → ℕ → ℤ) : Prop where
  diag : ∀ x z, z ≤ x → A x z = 0
  right : ∀ x z, A x z ≤ A x (z + 1) ∧ A x (z + 1) ≤ A x z + 1
  left : ∀ x z, A (x + 1) z ≤ A x z ∧ A x z ≤ A (x + 1) z + 1
  monge : ∀ x x' z z', x ≤ x' → x' ≤ z → z ≤ z' → A x z' + A x' z ≤ A x z + A x' z'

/-! ### Edits -/

/-- `w'` arises from `w` by inserting or deleting one height. All heights are distinct before and after. -/
inductive Edit : Word → Word → Prop
  | ins (u v : Word) (h : ℕ) : (u ++ h :: v).Nodup → Edit (u ++ v) (u ++ h :: v)
  | del (u v : Word) (h : ℕ) : (u ++ h :: v).Nodup → Edit (u ++ h :: v) (u ++ v)

/-- `d` edits in a row. -/
inductive Edits : ℕ → Word → Word → Prop
  | refl (w : Word) : w.Nodup → Edits 0 w w
  | step {d : ℕ} {w w' w'' : Word} : Edits d w w' → Edit w' w'' → Edits (d + 1) w w''

/-! ### Boxes -/

/-- Starts `x0, …, x1` and ends `z0, …, z1`. Only pairs with `x ≤ z` count. -/
structure Box where
  x0 : ℕ
  x1 : ℕ
  z0 : ℕ
  z1 : ℕ

/-- Two intervals whose first and whose last entries are feasible pairs. -/
def Box.Good (b : Box) : Prop := b.x0 ≤ b.x1 ∧ b.z0 ≤ b.z1 ∧ b.x0 ≤ b.z0 ∧ b.x1 ≤ b.z1

/-- `b` lies before `b'` in both coordinates; the ends may touch. -/
def Box.Before (b b' : Box) : Prop := b.x1 ≤ b'.x0 ∧ b.z1 ≤ b'.z0

/-- `D` equals `c` on every feasible pair of the box. -/
def Const (D : ℕ → ℕ → ℤ) (b : Box) (c : ℤ) : Prop :=
  ∀ x z, b.x0 ≤ x → x ≤ b.x1 → b.z0 ≤ z → z ≤ b.z1 → x ≤ z → D x z = c

/-- The best weighted end in the box for the start `x`. -/
def gain (C : ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (x : ℕ) : ℤ := opt (fun z => C x z + β z) (max x b.z0) b.z1

/-! ### Paths through `k` consecutive transfers

A path gives a height at each of the `k + 1` boundaries, as a function used on `0, …, k` only. -/

/-- A path through `k` transfers from `x` to `z`. -/
def IsPath (k : ℕ) (p : ℕ → ℕ) (x z : ℕ) : Prop := p 0 = x ∧ p k = z ∧ ∀ t < k, p t ≤ p (t + 1)

/-- The value of a path. -/
def pathVal (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (p : ℕ → ℕ) : ℤ := ∑ t ∈ Finset.range k, A t (p t) (p (t + 1))

/-- `C` is the composition of `A 0, …, A (k − 1)`. Only for `k ≥ 1`: without a transfer there is no path from `x` to `z > x`. -/
def Joins (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (C : ℕ → ℕ → ℤ) : Prop :=
  ∀ x z, x ≤ z → (∀ p, IsPath k p x z → pathVal A k p ≤ C x z) ∧ ∃ p, IsPath k p x z ∧ pathVal A k p = C x z

/-- A best path from `x` to `z`. -/
def IsOpt (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (C : ℕ → ℕ → ℤ) (p : ℕ → ℕ) (x z : ℕ) : Prop :=
  IsPath k p x z ∧ pathVal A k p = C x z

/-- A best path from `x` to a best weighted end in `{max x z0, …, z1}`. -/
def IsOptW (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (C : ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (p : ℕ → ℕ) (x : ℕ) : Prop :=
  IsOpt A k C p x (p k) ∧ max x b.z0 ≤ p k ∧ p k ≤ b.z1 ∧ C x (p k) + β (p k) = gain C β b x

/-- The canonical path that the algorithm returns: the least best end, then backwards the greatest best predecessor.
`P t` is the composition of the first `t` transfers. -/
def Canon (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (p : ℕ → ℕ) (x : ℕ) : Prop :=
  p 0 = x ∧ IsLeast (fun z => P k x z + β z) (max x b.z0) b.z1 (p k) ∧
    ∀ t, 1 ≤ t → t < k → IsGreatest (fun s => P t x s + A t s (p (t + 1))) x (p (t + 1)) (p t)

/-! ### Interfaces of the counted parts -/

/-- The logarithm in all bounds. -/
def lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- A structure for one snapshot of an array of `n` cells: made once, then asked with a list of cells that have changed since.
`changes` has distinct cells inside the array, each with its present content. -/
structure SnapAlg where
  St : Type
  build : Arr → Steps St
  ask : St → List (ℕ × Option ℤ) → ℕ → ℕ → Steps ℕ

/-- `S` is exact, costs `(n + 1) Φ n` to make and `(1 + e) Φ n` for a query with `e` changed cells. -/
def SnapAlg.Good (S : SnapAlg) (Φ : ℕ → ℕ) : Prop :=
  ∀ a : Arr, (S.build a).cost ≤ (a.length + 1) * Φ a.length ∧
    ∀ ch : List (ℕ × Option ℤ), (ch.map Prod.fst).Nodup → (∀ c ∈ ch, c.1 < a.length) → ∀ l r,
      (S.ask (S.build a).val ch l r).val = rangeLis (opsApply a ch) l r ∧
      (S.ask (S.build a).val ch l r).cost ≤ (1 + ch.length) * Φ a.length

end RangeLIS.Corridor
