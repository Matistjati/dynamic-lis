import RangeLIS.Curve.LTextLong
import RangeLIS.Curve.SPatchGood

/-!
# The text word for word, §9: **`lem_patch_list_c`** (lem:patch-list (c))

**Paper:** `lem:patch-list`.

A patch that is prepared by lem:ends is a `Patch`: its sign, and for each column its first and its last row, read in `≲ 1` time and not increasing (`Patch.Good`).  `sumOf ps` is the sum of the patches with their signs.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)

theorem apply_le (l a k m : ℕ) (h6 : 6 ≤ l) : (8 * (l ^ a + 2) + 8) * (m + 1) + 8 * (l ^ a + 2) * (k * (l + 3)) ≤ l ^ (a + 4) * (1 + m + k) := by
  have w : 1 ≤ l ^ a := Nat.one_le_pow _ _ (by omega)
  have p : l ^ (a + 4) = l ^ a * (l * l * (l * l)) := by ring
  have s : 36 ≤ l * l := Nat.mul_le_mul h6 h6
  have q : 32 * l ≤ l * l * (l * l) := by nlinarith
  rw [p]
  have c1 : 8 * (l ^ a + 2) + 8 ≤ l ^ a * (l * l * (l * l)) := by
    calc _ ≤ l ^ a * 32 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  have c2 : 8 * (l ^ a + 2) * (l + 3) ≤ l ^ a * (l * l * (l * l)) := by
    calc _ ≤ (l ^ a * 24) * (l + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = l ^ a * (24 * (l + 3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  calc _ = (8 * (l ^ a + 2) + 8) * (m + 1) + 8 * (l ^ a + 2) * (l + 3) * k := by ring
    _ ≤ l ^ a * (l * l * (l * l)) * (m + 1) + l ^ a * (l * l * (l * l)) * k := Nat.add_le_add (Nat.mul_le_mul_right _ c1) (Nat.mul_le_mul_right _ c2)
    _ = _ := by ring

/-- **lem:patch-list (c).**  "Let `k` patches with signs be given that have been prepared by lem:ends.  For an ordered list of `ℓ` boxes one finds in `≲ 1 + ℓ + k` time for all but at most `2k` boxes the constant value of the sum on the feasible pairs of the box."

`F i z`: the pair is feasible; `D` is the sum on the feasible pairs. -/
theorem lem_patch_list_c (a : ℕ) : ∃ b, ∀ (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (F : ℤ → ℤ → Prop) (D : Mat) (ps : List Patch), (∀ p ∈ ps, p.Good c₀ c₁ (L n ^ a)) → ps.length ≤ n → (∀ i z, F i z → D i z = sumOf ps i z) →
    ScreensOn n (maskScreen ps).test (full r₀ r₁ c₀ c₁) F D (fun ℓ => L n ^ b * (1 + ℓ + ps.length)) (2 * ps.length) := by
  refine ⟨a + 4, fun n r₀ r₁ c₀ c₁ F D ps h hk hD bs hb o _ => ?_⟩
  obtain ⟨a1, a2, a3⟩ := (maskScreen_good (r₀ := r₀) (r₁ := r₁) h (by have := lt_L n; omega : ps.length ≤ 2 ^ L n)).test bs hb o
  exact ⟨a1.imp fun _ _ g c hc i z h1 h2 => (hD i z h2).trans (g c hc i z h1), a2, a3.trans (apply_le _ _ _ _ (six_le n))⟩

end RangeLIS.Curve.Text
