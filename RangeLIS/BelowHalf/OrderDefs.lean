module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith

/-!
# Range LIS with both operations below `√n`, part 3: ordered maxima (definitions only)

Statements: `Order.lean` (products, extreme winners, what an edit does to a maximum), `OrderMask.lean` (masks), `OrderGrid.lean`
(the matrices and masks of the grid).

All orders are integers. A matrix may have **missing entries**: `ok i j` says that the entry is there. `Inc` is the condition of the proof on paper
in one sentence: if two crossed entries are there, the two straight ones are there too, and together they are at least as large.

A maximum is taken over the second index: `Win A j z` says that `z` is a best *site* of row `j`. For a fixed input `i` of a product
`max_z (F(i, z) + M(z, j))` the rows are the arguments `j`, see `offer`.

**Edits.** `Raised A B D`: `B` is `A` with one added to the entries in `D`. `B` is the *higher* state, also if the edit goes from `B` to `A`.
**Masks.** `Box D`: with two entries, one below and right of the other, `D` contains the rectangle between them. `Ends D a b`: the slices of `D`
are the half-open intervals `[a, b)`, and both ends never increase, also over empty slices (where `a = b`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Ord

/-- A matrix of integers in which entries may be missing. -/
structure PMat where
  ok : ℤ → ℤ → Prop
  val : ℤ → ℤ → ℤ

namespace PMat

/-- **Increasing differences**, with the existence of the straight entries. -/
def Inc (M : PMat) : Prop := ∀ ⦃i t j k : ℤ⦄, i ≤ t → j ≤ k → M.ok i k → M.ok t j →
  (M.ok i j ∧ M.ok t k) ∧ M.val i k + M.val t j ≤ M.val i j + M.val t k

/-- Some rows and some columns only. -/
def only (M : PMat) (R C : ℤ → Prop) : PMat := ⟨fun i j => (R i ∧ C j) ∧ M.ok i j, M.val⟩

/-- All entries exist only for sites in `lo … hi`. -/
def Within (A : PMat) (lo hi : ℤ) : Prop := ∀ j z, A.ok j z → lo ≤ z ∧ z ≤ hi

end PMat

/-! ### Winners -/

/-- `z` is a best site of row `j`. -/
def Win (A : PMat) (j z : ℤ) : Prop := A.ok j z ∧ ∀ w, A.ok j w → A.val j w ≤ A.val j z

/-- The maximum of row `j` is `v`; in particular the row is not empty. -/
def Best (A : PMat) (j v : ℤ) : Prop := ∃ z, Win A j z ∧ A.val j z = v

def Least (A : PMat) (j z : ℤ) : Prop := Win A j z ∧ ∀ w, Win A j w → z ≤ w

def Greatest (A : PMat) (j z : ℤ) : Prop := Win A j z ∧ ∀ w, Win A j w → w ≤ z

/-! ### Products -/

/-- What site `z` offers to argument `j`, for the input `i`. -/
def offer (F M : PMat) (i : ℤ) : PMat := ⟨fun j z => F.ok i z ∧ M.ok z j, fun j z => F.val i z + M.val z j⟩

/-- `C(i, j) = max_z (F(i, z) + M(z, j))`, over the sites where both entries exist. -/
def IsProd (F M C : PMat) : Prop := ∀ i j, (C.ok i j ↔ ∃ z, F.ok i z ∧ M.ok z j) ∧ (C.ok i j → Best (offer F M i) j (C.val i j))

/-! ### Edits and masks -/

/-- `B` is `A`, with one added to the entries in `D`. -/
def Raised (A B : PMat) (D : ℤ → ℤ → Prop) : Prop := ∀ j z, (B.ok j z ↔ A.ok j z) ∧
  (A.ok j z → (D j z → B.val j z = A.val j z + 1) ∧ (¬ D j z → B.val j z = A.val j z))

/-- With two comparable entries the rectangle between them. -/
def Box (D : ℤ → ℤ → Prop) : Prop := ∀ ⦃z x w y z' x' : ℤ⦄, D z x → D w y → z ≤ z' → z' ≤ w → x ≤ x' → x' ≤ y → D z' x'

/-- The slice of row `z` is `[a z, b z)`, and the ends never increase. -/
structure Ends (D : ℤ → ℤ → Prop) (a b : ℤ → ℤ) : Prop where
  lower : Antitone a
  upper : Antitone b
  le : ∀ z, a z ≤ b z
  mem : ∀ z x, D z x ↔ a z ≤ x ∧ x < b z

/-- The number `x` brought into `c … d + 1`. -/
def clampI (c d x : ℤ) : ℤ := min (max x c) (d + 1)

end RangeLIS.BelowHalf.Ord
