import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.RIndexGood
import RangeLIS.Curve.STreeGood

/-!
# The text word for word, §9: **`lem_signed`**, **`lem_history`**, **`lem_compress`**

**Paper:** `lem:signed`, `lem:history`.

A *screen* of `D`: "gets an ordered list of boxes.  For every box it returns a number that is the value of `D` on all feasible pairs of the box, or it *flags* the box" (`none`): `Screens`.  The rectangle of all pairs is `full r₀ r₁ c₀ c₁`; all its pairs count, a function is extended by 0 to pairs that are not feasible ("also if pairs that are not feasible count with the value 0").
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price lg)

/-- `t` is a screen of `D` on the pairs of `S`: on `ℓ` ordered boxes it takes `price ℓ` time and flags at most `flags` boxes. -/
def Screens (t : List Box → Steps (List (Option ℤ))) (S : Shape) (D : Mat) (price : ℕ → ℕ) (flags : ℕ) : Prop := ∀ bs : List Box, (∀ b ∈ bs, b.In S) → Ordered bs →
  List.Forall₂ (fun b o => ∀ c ∈ o, ∀ i z, b.Has i z → D i z = c) bs (t bs).val ∧ (t bs).val.countP Option.isNone ≤ flags ∧ (t bs).cost ≤ price bs.length

/-- `v` is a service for the values of `g` on ordered points. -/
def Values (v : List (ℤ × ℤ) → Steps (List ℤ)) (S : Shape) (g : Mat) (price : ℕ → ℕ) : Prop := ∀ ps : List (ℤ × ℤ), (∀ x ∈ ps, S.Feas x.1 x.2) → OrderedPts ps →
  (v ps).val = ps.map (fun x => g x.1 x.2) ∧ (v ps).cost ≤ price ps.length

/-- The sizes: not empty, and no axis is longer than `n`. -/
structure Sizes (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) : Prop where
  rows : r₀ ≤ r₁ ∧ r₁ - r₀ ≤ n
  cols : c₀ ≤ c₁ ∧ c₁ - c₀ ≤ n

/-- **lem:signed (Signed rectangles).**  "Let `D` be the sum of `e` signed indicator functions of rectangles.  In `≲ 1 + e` time one can prepare `D` such that a value `D(i,z)` is read, and the question whether `D` is constant on a given rectangle is answered, in `≲ 1` time."

The signs may be any integers.  The question returns the constant, or `none` if there is none. -/
theorem lem_signed : ∃ b, ∀ (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (rs : List Rect), Sizes n r₀ r₁ c₀ c₁ → rs.length ≤ n → (∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) → let A := rectsT r₀ r₁ c₀ c₁ rs
    A.cost ≤ L n ^ b * (1 + rs.length) ∧
    (∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → (A.val.readT i z).val = rectSum rs i z ∧ (A.val.readT i z).cost ≤ L n ^ b) ∧
    ∀ R : Box, R.In (full r₀ r₁ c₀ c₁) → (∀ c, (A.val.testT R).val = some c ↔ ∀ i z, R.Has i z → rectSum rs i z = c) ∧ (A.val.testT R).cost ≤ L n ^ b := by
  obtain ⟨P, hP⟩ := rectGood
  refine ⟨P.c + P.e + 0 + 1, fun n r₀ r₁ c₀ c₁ rs s h h' => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hP n r₀ r₁ c₀ c₁ rs s.rows.1 s.rows.2 s.cols.1 s.cols.2 h'
  have u : P.unit (n + rs.length) 0 ≤ L n ^ (P.c + P.e + 0 + 1) := unit_le (a := 0) P ((DynLIS.CubeBlock.K3.lg_mono (by omega : n + rs.length ≤ 2 * n)).trans (lg_two_le_L n)) (Nat.zero_le _)
  exact ⟨g1.trans (by rw [Nat.add_comm 1]; exact Nat.mul_le_mul_right _ u), fun i z f => ⟨(g2 i z f).1, (g2 i z f).2.trans u⟩, fun R hR => ⟨(g3 R hR).1, (g3 R hR).2.trans u⟩⟩

/-- **lem:history (A history of comparisons).**  "Let `D = D₁ + … + D_q`, where `D_f` is prepared as in lem:signed and is also a sum of `k_f ≥ 1` signed patches.  Let `k = k₁ + … + k_q`.  A screen of `D` on a list of `ℓ` boxes takes `≲ 1 + ℓ + k` time and flags `≲ k` boxes."

`C.1` are the rectangles of `D_f` and `C.2 = k_f`; at most `2 k` boxes are flagged.  The program gets the prepared `D_f` only. -/
theorem lem_history : ∃ b, ∀ (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (Cs : List (List Rect × ℕ)), Sizes n r₀ r₁ c₀ c₁ →
    (∀ C ∈ Cs, C.1.length ≤ n ∧ (∀ x ∈ C.1, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ Masks (full r₀ r₁ c₀ c₁) C.2 (rectSum C.1) ∧ 1 ≤ C.2) →
    let k := (Cs.map Prod.snd).sum
    Screens (sumScreen (Cs.map fun C => (rectsT r₀ r₁ c₀ c₁ C.1).val.testT)).test (full r₀ r₁ c₀ c₁) (fun i z => (Cs.map fun C => rectSum C.1 i z).sum) (fun ℓ => L n ^ b * (1 + ℓ + k)) (2 * k) := by
  obtain ⟨P, hP⟩ := comparisonGood
  refine ⟨P.c + P.e + 0 + 1, fun n r₀ r₁ c₀ c₁ Cs s h => ?_⟩
  intro k bs hb o
  have g := (hP n n r₀ r₁ c₀ c₁ Cs s.rows.1 s.rows.2 s.cols.1 s.cols.2 h).test bs hb o
  have u : P.unit (n + n) 0 ≤ L n ^ (P.c + P.e + 0 + 1) := unit_le (a := 0) P (by rw [← two_mul]; exact lg_two_le_L n) (Nat.zero_le _)
  have e1 : countSum (Cs.map fun C => (rectSum C.1, C.2)) = k := by unfold countSum; rw [List.map_map]; rfl
  have e2 : matSum (Cs.map fun C => (rectSum C.1, C.2)) = fun i z => (Cs.map fun C => rectSum C.1 i z).sum := by funext i z; unfold matSum; rw [List.map_map]; rfl
  rw [e1, e2] at g
  refine ⟨g.1, g.2.1, g.2.2.trans ?_⟩
  calc _ = P.unit (n + n) 0 * (1 + bs.length + k) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ u

end RangeLIS.Curve.Text
