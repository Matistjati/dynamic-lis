import RangeLIS.Curve.HOne
import RangeLIS.Curve.HChain

/-!
# Old rows (lem:old-row), part 1: the numbers of the statement

**Paper (short proof):** `lem:old-row`, `eq:potential`.

The mathematics is written for **places** `0, 1, …, ℓ, ℓ+1`.  The requests are `1 … ℓ`; the places `0` and `ℓ+1` are the "missing neighbours", with the first and the last row as both winners and with `D = 0`.  So a block of requests between two solved neighbours is a pair `a < b` of places.

`H j s = F°_{i_j}(s) + σ°(s, z_j)`, `K j s = H j s + D j s`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Curve (vary)
open RangeLIS.Curve.High (osc First Best sumL)

/-- The data of the lemma: rows `r0 … r1`, `ℓ` requests, `H`, `D`, the intervals `[lo j, hi j] = I_j`. -/
structure Data where
  (r0 r1 : ℤ)
  len : ℕ
  (H D : ℕ → ℤ → ℤ)
  (lo hi : ℕ → ℤ)

/-- `K_j(s) = H_j(s) + D_j(s)` -/
def Data.K (T : Data) (j : ℕ) (s : ℤ) : ℤ := T.H j s + T.D j s

/-- A segment `{j} × [lo, hi]`. -/
structure Piece1 where
  j : ℕ
  (lo hi : ℤ)

/-- **An ordered list of segments** `{j} × U`.  The numbers `j` grow strictly: this is all that the proof needs, and it makes the hypothesis on `Θ` weaker. -/
def Segs (T : Data) (l : List Piece1) : Prop :=
  l.Pairwise (fun x y => x.j < y.j ∧ x.hi ≤ y.lo) ∧ ∀ x ∈ l, (1 ≤ x.j ∧ x.j ≤ T.len) ∧ T.r0 ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ T.r1

/-- "`Θ` is the largest possible sum of variations of `D_j` on `U` over an ordered list of segments `{j} × U`": here every upper bound of these sums. -/
def Budget (T : Data) (Θ : ℕ) : Prop := ∀ l, Segs T l → sumL l (fun x => vary (T.D x.j) x.lo x.hi) ≤ Θ

/-- **The hypotheses, with the winners.**  `s j`: "the least best row of `K_j`"; `q j`: "the least best row of `H_j`, the old winner".  That the `s_j` do not decrease follows from `mem` and `ord`. -/
structure Data.Ok (T : Data) (s q : ℕ → ℤ) : Prop where
  rows : T.r0 ≤ T.r1
  /-- "For `j < j'` the difference `H_{j'} - H_j` does not decrease with the row" -/
  rise : ∀ j j' x y, 1 ≤ j → j ≤ j' → j' ≤ T.len → T.r0 ≤ x → x ≤ y → y ≤ T.r1 → T.H j' x - T.H j x ≤ T.H j' y - T.H j y
  inside : ∀ j, 1 ≤ j → j ≤ T.len → T.r0 ≤ T.lo j ∧ T.hi j ≤ T.r1
  /-- "intervals `I_j ∋ s_j` are given which form an ordered list" -/
  mem : ∀ j, 1 ≤ j → j ≤ T.len → T.lo j ≤ s j ∧ s j ≤ T.hi j
  ord : ∀ j j', 1 ≤ j → j < j' → j' ≤ T.len → T.hi j ≤ T.lo j'
  new : ∀ j, 1 ≤ j → j ≤ T.len → First T.r0 T.r1 (T.K j) (s j)
  old : ∀ j, 1 ≤ j → j ≤ T.len → First T.r0 T.r1 (T.H j) (q j)
  /-- the missing neighbours -/
  left : s 0 = T.r0 ∧ q 0 = T.r0 ∧ T.D 0 = fun _ => 0
  right : s (T.len + 1) = T.r1 ∧ q (T.len + 1) = T.r1 ∧ T.D (T.len + 1) = fun _ => 0

/-- **Case 1**: `P = [s_a, s_b]` and `Q = [q_a, q_b]` meet. -/
def Meets (s q : ℕ → ℤ) (a b : ℕ) : Prop := q a ≤ s b ∧ s a ≤ q b

/-- The interval `U = P ∪ Q` of a block in case 1. -/
def uL (s q : ℕ → ℤ) (a : ℕ) : ℤ := min (s a) (q a)
def uR (s q : ℕ → ℤ) (b : ℕ) : ℤ := max (s b) (q b)

/-- The order of the rows in the direction of case 2: `f = true` if `q_r < s_l` (the text), `f = false` for "the other direction". -/
def Dir (f : Bool) (x y : ℤ) : Prop := if f then x ≤ y else y ≤ x

/-- The end of the block where the potential starts (`s_a` in the text), and the other one. -/
def near (s : ℕ → ℤ) (f : Bool) (a b : ℕ) : ℤ := if f then s a else s b
def far (s : ℕ → ℤ) (f : Bool) (a b : ℕ) : ℤ := if f then s b else s a
/-- The solved request at the far end. -/
def farJ (f : Bool) (a b : ℕ) : ℕ := if f then b else a

/-- **The potential** (eq:potential) `Φ(a,b) = H(s_b) - H(s_a) + osc_b(P)`, for the fixed row `H = H_B`; in the other direction `H(s_a) - H(s_b) + osc_a(P)`. -/
noncomputable def pot (T : Data) (s : ℕ → ℤ) (f : Bool) (B a b : ℕ) : ℤ := T.H B (far s f a b) - T.H B (near s f a b) + osc (s a) (s b) (T.D (farJ f a b))

/-- The row `B` that is used for all requests of a block in case 2: `B = r` in the text. -/
structure Side (T : Data) (f : Bool) (B a b : ℕ) : Prop where
  one : 1 ≤ a
  lt : a < b
  top : b ≤ T.len
  b1 : 1 ≤ B
  b2 : B ≤ T.len
  side : if f then b ≤ B else B ≤ a

end RangeLIS.Short.OldRow
