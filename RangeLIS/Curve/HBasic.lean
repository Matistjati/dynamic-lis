import RangeLIS.Curve.RStatements

/-!
# Letter H (corrected maxima on several inputs): maxima, winners, oscillation

**Paper:** `thm:ordered-maxima`.

The text is H, H1–H6, here with **full** matrices: every pair of a rectangle has an entry.

The words of `Basic.lean` are used: `Rising (full …)` (increasing differences on a rectangle), `Splits` (a list of runs), `vary` (internal variation), `Path`, `Boxed`, `Edit` (masks), and `Solver`, `Solver.Good` of the files `R*` (the old persistent optimizer).
All matrices are **full**: infeasible entries have the steep values of (13.2), as in the text.  New here: the maximum on an interval, its winners, and the oscillation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

/-- The maximum of `f` on `[lo, hi]`; `0` if the interval is empty. -/
def mx (lo hi : ℤ) (f : ℤ → ℤ) : ℤ := if h : lo ≤ hi then (Finset.Icc lo hi).sup' (Finset.nonempty_Icc.2 h) f else 0

/-- `x` is a place of the maximum of `f` on `[lo, hi]` (a *winner*). -/
def Best (lo hi : ℤ) (f : ℤ → ℤ) (x : ℤ) : Prop := (lo ≤ x ∧ x ≤ hi) ∧ ∀ y, lo ≤ y → y ≤ hi → f y ≤ f x

/-- `x` is the **least** winner. -/
def First (lo hi : ℤ) (f : ℤ → ℤ) (x : ℤ) : Prop := Best lo hi f x ∧ ∀ y, Best lo hi f y → x ≤ y

/-- **Oscillation**: maximum minus minimum on `[lo, hi]`, zero on the empty interval. -/
def osc (lo hi : ℤ) (f : ℤ → ℤ) : ℤ := mx lo hi f + mx lo hi fun x => -f x

/-- The sum of a function over a list. -/
abbrev sumL {α : Type} (l : List α) (f : α → ℕ) : ℕ := (l.map f).sum

end RangeLIS.Curve.High
