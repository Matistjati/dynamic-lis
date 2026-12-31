import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.TCrossGood

/-!
# The text word for word, §9: **`lem_static_index`** (lem:static-index, Static transfers)

**Paper:** `lem:static-index`.

The slab has the slots `(s₀, s₁]`, the range of heights is `[h₀, h₁]`, `Z` are the `m` points in it: "The points in the range are those with heights in `(h₋, h₊]`" (`Pts`).  `trans Z s₀ s₁ x z = T(x,z)`, "extended by `0` to `x > z`".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Ord (PMat)
open RangeLIS.BelowHalf.Sel (Names NameReads Tree Right)
open DynLIS.CubeOuter (Price lg)

/-- **lem:static-index (a).**  "In `≲ 1 + m` time one can prepare the transfer `T(x,z)`, `h₋ ≤ x ≤ z ≤ h₊`, so that it is read directly, and describe it, extended by `0` to `x > z`, as a sum of `≲ 1 + m` signed rectangles."  At most `2 m + 1` rectangles. -/
theorem lem_static_index_a : ∃ b, ∀ (n : ℕ) (Z : List Point) (s₀ s₁ h₀ h₁ : ℤ), Pts Z s₀ s₁ h₀ h₁ → s₀ ≤ s₁ → h₀ ≤ h₁ → h₁ - h₀ ≤ n → Z.length ≤ n → let r := triangleT Z s₁ h₀ h₁
    r.cost ≤ L n ^ b * (1 + Z.length) ∧
    (∀ x z, h₀ ≤ x → x ≤ z → z ≤ h₁ → (r.val.1.readT x s₁ z).val = trans Z s₀ s₁ x z ∧ (r.val.1.readT x s₁ z).cost ≤ L n ^ b) ∧
    r.val.2.length ≤ 2 * Z.length + 1 ∧ Rects r.val.2 ∧ ∀ x z, (full h₀ h₁ h₀ h₁).Feas x z → rectSum r.val.2 x z = trans Z s₀ s₁ x z := by
  obtain ⟨P, hP⟩ := triangleGood
  obtain ⟨R, hR⟩ := staticGood
  refine ⟨(P.c + P.e + 0 + 1) + (R.c + R.e + 0 + 1), ?_⟩
  intro n Z s₀ s₁ h₀ h₁ h1 h2 h3 h4 h5 r
  obtain ⟨g1, g2, g3, g4, g5⟩ := hP n Z s₀ s₁ h₀ h₁ h1 h2 h3 h4 h5
  obtain ⟨-, q⟩ := hR n Z s₀ s₁ h₀ h₁ h1 h5
  have u : P.unit n 0 ≤ L n ^ (P.c + P.e + 0 + 1) := unit_le (a := 0) P (lg_le_L n) (Nat.zero_le _)
  have u' : R.unit n 0 ≤ L n ^ (R.c + R.e + 0 + 1) := unit_le (a := 0) R (lg_le_L n) (Nat.zero_le _)
  refine ⟨g5.trans (Nat.mul_le_mul (u.trans (pow_mono n (by omega))) (by omega)), fun x z _ x2 _ => ?_, g3, g2, g4⟩
  obtain ⟨q1, q2⟩ := q x s₁ z x2 h2
  have e : r.val.1 = (transferT Z).val := g1
  rw [e]
  exact ⟨q1.trans (if_pos x2).symm, q2.trans (u'.trans (pow_mono n (by omega)))⟩

/-- **lem:static-index (b).**  "Let `[x₁,x₂] × [z₁,z₂]` be a rectangle with `x₂ ≤ z₁`, let `T(x₁,z₂) ≤ V'`, and let `T` be read directly.  In `≲ 1 + V'` time one can describe `T` on the rectangle by `≲ 1 + V'` signed rectangles, and build a selector as in lem:shared for any ordered family of inputs whose weights do not decrease and are read directly."

`F i x`, `lo i ≤ x`: the inputs `i₀ … i₁` (`Names`: ordered, first sites and weights do not decrease).  `Right`: the selector answers for every input, column and interval of sites, with the maximum and its least and greatest site, or `none`. -/
theorem lem_static_index_b (a : ℕ) : ∃ b, ∀ (n V : ℕ) (Z : List Point) (s₀ s₁ x₁ x₂ z₁ z₂ : ℤ) (read : Entry), Sorted Z → (Z.map Prod.snd).Nodup → s₀ ≤ s₁ → x₁ ≤ x₂ → x₂ ≤ z₁ → z₁ ≤ z₂ → x₂ - x₁ ≤ n → z₂ - z₁ ≤ n →
    score Z (s₀, x₁) (s₁, z₂) ≤ V → read.Reads (full x₁ x₂ z₁ z₂) (trans Z s₀ s₁) (L n ^ a) → let r := crossT read x₁ x₂ z₁ z₂
    (Rects r.val.2 ∧ r.val.2.length ≤ 2 * V + 1 ∧ (∀ x z, (full x₁ x₂ z₁ z₂).Feas x z → rectSum r.val.2 x z = score Z (s₀, x) (s₁, z)) ∧ r.cost ≤ L n ^ b * (1 + V)) ∧
    ∀ (f : Entry) (low : ℤ → Steps ℤ) (F : PMat) (lo : ℤ → ℤ) (i₀ i₁ : ℤ), i₁ - i₀ ≤ n → Names i₀ i₁ x₁ x₂ F lo → NameReads f low (L n ^ a) i₀ i₁ F lo →
      let t := crossSelT f low read i₀ i₁ x₁ x₂ z₁ z₂ r.val.1
      Right (crossSrc f low read z₁) ⟨i₀, i₁, x₁, x₂, z₂⟩ t.val F (crossMat (trans Z s₀ s₁) x₁ x₂ z₁ z₂) (L n ^ b) ∧ t.cost ≤ L n ^ b * (1 + V) := by
  obtain ⟨P, hP⟩ := crossGood
  obtain ⟨R, hR⟩ := crossSelGood
  refine ⟨(P.c + P.e + a + 1) + (R.c + R.e + a + 1), ?_⟩
  intro n V Z s₀ s₁ x₁ x₂ z₁ z₂ read h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 r
  have X := transferCrossing Z s₀ s₁ x₁ x₂ z₁ z₂ V h1 h2 h3 h4 h5 h6 h9
  have u : P.unit n (L n ^ a) ≤ L n ^ ((P.c + P.e + a + 1) + (R.c + R.e + a + 1)) := (unit_le (a := a) P (lg_le_L n) le_rfl).trans (pow_mono n (by omega))
  have u' : R.unit n (L n ^ a) ≤ L n ^ ((P.c + P.e + a + 1) + (R.c + R.e + a + 1)) := (unit_le (a := a) R (lg_le_L n) le_rfl).trans (pow_mono n (by omega))
  obtain ⟨g1, g2, g3, -, g4⟩ := hP n _ V _ read x₁ x₂ z₁ z₂ X h7 h8 h10
  refine ⟨⟨g1, g2, fun x z k => (g3 x z k).trans (if_pos (by have := feas_full.1 k; omega)), g4.trans (Nat.mul_le_mul u (by omega))⟩, fun f low F lo i₀ i₁ k1 k2 k3 => ?_⟩
  obtain ⟨c1, c2⟩ := hR n _ V _ read f low F lo i₀ i₁ x₁ x₂ z₁ z₂ X k1 h7 h8 k2 k3 h10
  refine ⟨fun i x p q i1 i2 i3 => ?_, c2.trans (Nat.mul_le_mul u' (by omega))⟩
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := c1 i x p q i1 i2 i3
  exact ⟨⟨d1, d2.trans u'⟩, d3, d4.trans u'⟩

end RangeLIS.Curve.Text
