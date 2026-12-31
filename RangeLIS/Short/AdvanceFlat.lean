import RangeLIS.Short.AdvanceMove

/-!
# Short proof: the runs of one row from an exact test

**Paper:** `lem:advance`: the changes of the profiles at the first cut, "helpers … for the starting legs", which are finished.

`rowRuns_spec`: by halving.  At each of the `e` levels at most `vary` intervals are not constant, so there are at most `1 + 2 e · vary` pieces, and as many tests.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Store (Splits)

/-- The pieces for `lo … hi`, in front of pieces for what is behind. -/
theorem rowRuns_spec {t : BoxTest} {r₀ r₁ c₀ c₁ : ℤ} {D : Mat} {κ : ℕ} (ht : Exact t (full r₀ r₁ c₀ c₁) D κ) {i : ℤ} (i1 : r₀ ≤ i) (i2 : i ≤ r₁) : ∀ (e : ℕ) (lo hi : ℤ) (acc : List Piece) (h : ℤ), c₀ ≤ lo → lo ≤ hi → hi ≤ c₁ → hi - lo < 2 ^ e → hi ≤ h →
    Splits (D i) h (hi + 1) acc → let r := rowRunsT t i e lo hi acc
      Splits (D i) h lo r.val ∧ r.val.length ≤ acc.length + 1 + 2 * e * vary (D i) lo hi ∧ r.cost ≤ (κ + 1) * (1 + 2 * e * vary (D i) lo hi)
  | e, lo, hi, acc, h, h0, h1, h2, h3, h4, hacc => by
    have bx : (⟨i, i, lo, hi⟩ : Box).In (full r₀ r₁ c₀ c₁) := ⟨⟨le_rfl, h1⟩, fun p j q => feas_full.2 (by obtain ⟨⟨a, b⟩, c, d⟩ := q; dsimp only at a b c d; omega)⟩
    obtain ⟨t1, t2⟩ := ht _ bx
    have one : ∀ c, (t ⟨i, i, lo, hi⟩).val = some c → Splits (D i) h lo ((lo, hi, c) :: acc) := fun c hc =>
      ⟨⟨rfl, h1, h4⟩, fun z z1 z2 => (t1 c).1 hc i z ⟨⟨le_rfl, le_rfl⟩, z1, z2⟩, hacc⟩
    have two : (∃ c, (t ⟨i, i, lo, hi⟩).val = some c) ∨ (t ⟨i, i, lo, hi⟩).val = none ∧ 1 ≤ vary (D i) lo hi := by
      cases o : (t ⟨i, i, lo, hi⟩).val with
      | some c => exact .inl ⟨c, rfl⟩
      | none =>
        refine .inr ⟨rfl, ?_⟩
        by_contra k
        have fl := fun p p1 p2 => flat_of_vary (g := D i) (l := lo) (h := hi) (by omega) (p := p) p1 p2
        have := (t1 (D i lo)).2 fun p j q => by
          obtain ⟨⟨a, b⟩, c, d⟩ := q
          dsimp only at a b c d
          rw [le_antisymm b a]; exact fl j c d
        rw [o] at this; cases this
    cases e with
    | zero =>
      have eq : hi = lo := by rw [pow_zero] at h3; omega
      subst eq
      obtain ⟨c, hc⟩ | ⟨-, v⟩ := two
      · simp only [rowRunsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, hc, Option.getD_some, List.length_cons]
        exact ⟨one c hc, by omega, by ring_nf; omega⟩
      · simp [vary] at v
    | succ e =>
      obtain ⟨c, hc⟩ | ⟨hc, v⟩ := two
      · simp only [rowRunsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, hc, List.length_cons]
        refine ⟨one c hc, by omega, ?_⟩
        calc _ ≤ (κ + 1) * 1 := by omega
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      · have lt : lo < hi := by
          by_contra q
          have : hi = lo := by omega
          subst this; simp [vary] at v
        rw [pow_succ] at h3
        have m1 : lo ≤ (lo + hi) / 2 := by omega
        have m2 : (lo + hi) / 2 < hi := by omega
        obtain ⟨a1, a2, a3⟩ := rowRuns_spec ht i1 i2 e ((lo + hi) / 2 + 1) hi acc h (by omega) (by omega) h2 (by omega) h4 hacc
        obtain ⟨b1, b2, b3⟩ := rowRuns_spec ht i1 i2 e lo ((lo + hi) / 2) (rowRunsT t i e ((lo + hi) / 2 + 1) hi acc).val h h0 m1 (by omega) (by omega) (by omega) a1
        simp only [rowRunsT, val_bind, cost_bind, cost_tick, hc]
        have v1 := vary_add (g := D i) (l := lo) (m := (lo + hi) / 2) (h := hi) m1 m2.le
        have v2 := vary_mono (g := D i) (l := (lo + hi) / 2) (h := hi) (l' := (lo + hi) / 2 + 1) (h' := hi) (by omega) le_rfl
        generalize vary (D i) lo ((lo + hi) / 2) = x at *
        generalize vary (D i) ((lo + hi) / 2) hi = y at *
        generalize vary (D i) ((lo + hi) / 2 + 1) hi = y' at *
        generalize vary (D i) lo hi = w at *
        have k1 : 2 * e * x + 2 * e * y' ≤ 2 * e * w := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        have k2 : 2 * (e + 1) * w = 2 * e * w + 2 * w := by ring
        refine ⟨b1, by omega, ?_⟩
        calc _ ≤ (κ + 1) + ((κ + 1) * (1 + 2 * e * y') + (κ + 1) * (1 + 2 * e * x)) := by omega
          _ = (κ + 1) * (3 + (2 * e * x + 2 * e * y')) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end RangeLIS.Short
