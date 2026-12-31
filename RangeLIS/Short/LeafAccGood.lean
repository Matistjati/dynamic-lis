import RangeLIS.Short.LeafAcc
import RangeLIS.Short.LeafSide

/-!
# Leaf units, part 4: the accumulator of one matrix is right

**Paper (short proof):** `lem:signed`, `lem:history`.

`Acc.Is`: `k` stored comparisons lead from the matrix `A` to `B`.  **`push_is`**: one event more; **`close_is`**: `lem:signed` for the whole change; **`side_good`**: the helper is right, with `2 k` flags.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price)

variable {a : Acc} {r₀ r₁ c₀ c₁ : ℤ} {A B C : Mat} {k κ N : ℕ}

/-- The numbers are those of a shape with at most `n` rows and columns. -/
structure Box4 (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) : Prop where
  rows : r₀ ≤ r₁ ∧ r₁ - r₀ ≤ n
  cols : c₀ ≤ c₁ ∧ c₁ - c₀ ≤ n

def Nice (rs : List Rect) : Prop := ∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂

structure Acc.Is (a : Acc) (r₀ r₁ c₀ c₁ : ℤ) (A B : Mat) (k κ N : ℕ) : Prop where
  parts : ∃ Ds : List (Mat × ℕ), List.Forall₂ (fun t D => Exact t (full r₀ r₁ c₀ c₁) D.1 κ ∧ Masks (full r₀ r₁ c₀ c₁) D.2 D.1 ∧ 1 ≤ D.2) a.tests Ds ∧ countSum Ds = k ∧
    ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → matSum Ds i z = B i z - A i z
  nice : Nice a.rects
  sum : ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → rectSum a.rects i z = B i z - A i z
  few : a.rects.length ≤ k * N

theorem none_is (e : ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → B i z = A i z) : Acc.none.Is r₀ r₁ c₀ c₁ A B 0 κ N :=
  ⟨⟨[], .nil, rfl, fun i z f => by rw [e i z f]; simp [matSum]⟩, fun x hx => absurd hx List.not_mem_nil, fun i z f => by rw [e i z f]; simp [Acc.none, rectSum], Nat.zero_le _⟩

/-- Only the entries matter. -/
theorem Acc.Is.congr {A' B' : Mat} (h : a.Is r₀ r₁ c₀ c₁ A B k κ N) (e : ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → A' i z = A i z) (e' : ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → B' i z = B i z) :
    a.Is r₀ r₁ c₀ c₁ A' B' k κ N :=
  ⟨let ⟨Ds, h1, h2, h3⟩ := h.parts; ⟨Ds, h1, h2, fun i z f => by rw [h3 i z f, e i z f, e' i z f]⟩, h.nice, fun i z f => by rw [h.sum i z f, e i z f, e' i z f], h.few⟩

theorem sum_append (X Y : List Rect) (i z : ℤ) : rectSum (X ++ Y) i z = rectSum X i z + rectSum Y i z := by unfold rectSum; rw [List.map_append, List.sum_append]

/-- **One event more.** -/
theorem push_is {P : Price} (hP : RectGood P) {n : ℕ} (hb : Box4 n r₀ r₁ c₀ c₁) (h : a.Is r₀ r₁ c₀ c₁ A B k κ N) {rs : List Rect} (h1 : Nice rs) (h2 : rs.length ≤ N) (hκ : P.unit (n + N) 0 ≤ κ)
    (h3 : ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → rectSum rs i z = C i z - B i z) (h4 : Masks (full r₀ r₁ c₀ c₁) 1 fun i z => C i z - B i z) :
    (a.push r₀ r₁ c₀ c₁ rs).val.Is r₀ r₁ c₀ c₁ A C (k + 1) κ N ∧ (a.push r₀ r₁ c₀ c₁ rs).cost ≤ (κ + 1) * (N + 1) := by
  have u : P.unit (n + rs.length) 0 ≤ κ := le_trans (by unfold Price.unit; have := DynLIS.CubeBlock.K3.lg_mono (show n + rs.length ≤ n + N by omega); gcongr) hκ
  obtain ⟨g1, -, g3⟩ := hP n r₀ r₁ c₀ c₁ rs hb.rows.1 hb.rows.2 hb.cols.1 hb.cols.2 h1
  obtain ⟨Ds, d1, d2, d3⟩ := h.parts
  refine ⟨⟨⟨(rectSum rs, 1) :: Ds, .cons ⟨fun b hb => ⟨(g3 b hb).1, (g3 b hb).2.trans u⟩, h4.congr h3, le_rfl⟩ d1, ?_, fun i z f => ?_⟩, fun x hx => ?_, fun i z f => ?_, ?_⟩, ?_⟩
  · change (List.map _ _).sum = _ at d2
    simp only [countSum, List.map_cons, List.sum_cons, d2]; omega
  · have := d3 i z f
    simp only [matSum] at this ⊢
    rw [List.map_cons, List.sum_cons, this]; dsimp only; rw [h3 i z f]; ring
  · rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · exact h.nice x hx
  · change rectSum (rs ++ a.rects) i z = _
    rw [sum_append, h3 i z f, h.sum i z f]; ring
  · change (rs ++ a.rects).length ≤ _
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    have := h.few; omega
  · have : (a.push r₀ r₁ c₀ c₁ rs).cost = (rectsT r₀ r₁ c₀ c₁ rs).cost + (rs.length + 1) := by simp [Acc.push]
    rw [this, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (g1.trans (Nat.mul_le_mul u (by omega))) (by omega)

/-- **`finish`.** -/
theorem close_is {P : Price} (hP : RectGood P) {n : ℕ} (hb : Box4 n r₀ r₁ c₀ c₁) (h : a.Is r₀ r₁ c₀ c₁ A B k κ N) (hκ : P.unit (n + k * N) 0 ≤ κ) :
    (a.close r₀ r₁ c₀ c₁).val.Is r₀ r₁ c₀ c₁ A B k κ N ∧ (∃ t, (a.close r₀ r₁ c₀ c₁).val.flat = some t ∧ Exact t (full r₀ r₁ c₀ c₁) (fun i z => B i z - A i z) κ) ∧
      (a.close r₀ r₁ c₀ c₁).cost ≤ κ * (k * N + 1) := by
  have few := h.few
  have u : P.unit (n + a.rects.length) 0 ≤ κ := le_trans (by unfold Price.unit; have := DynLIS.CubeBlock.K3.lg_mono (show n + a.rects.length ≤ n + k * N by omega); gcongr) hκ
  obtain ⟨g1, -, g3⟩ := hP n r₀ r₁ c₀ c₁ a.rects hb.rows.1 hb.rows.2 hb.cols.1 hb.cols.2 h.nice
  refine ⟨⟨h.parts, h.nice, h.sum, h.few⟩, ⟨_, rfl, Low.exact_congr g3 h.sum u⟩, ?_⟩
  have : (a.close r₀ r₁ c₀ c₁).cost = (rectsT r₀ r₁ c₀ c₁ a.rects).cost := by simp [Acc.close]
  rw [this]
  exact g1.trans (Nat.mul_le_mul u (by omega))

/-- **The helper.** -/
theorem side_good {P : Price} (hP : SumGood P) {n : ℕ} (hb : Box4 n r₀ r₁ c₀ c₁) (h : a.Is r₀ r₁ c₀ c₁ A B k κ N) (p : Low.Near (full r₀ r₁ c₀ c₁) k A B) {old new : Entry} {ω : ℕ} (hκ : κ ≤ ω) (hP' : P.unit n κ ≤ ω)
    (ho : old.Reads (full r₀ r₁ c₀ c₁) A ω) (hn : new.Reads (full r₀ r₁ c₀ c₁) B ω) {fin : Prop} (hf : fin → 0 < k → ∃ t, a.flat = some t ∧ Exact t (full r₀ r₁ c₀ c₁) (fun i z => B i z - A i z) κ)
    (h0 : k = 0 → a.flat = none) : (sideOf old new a).Good (full r₀ r₁ c₀ c₁) A B k ω ω (2 * k) (ω * k) fin := by
  obtain ⟨Ds, d1, d2, d3⟩ := h.parts
  have s := hP n κ r₀ r₁ c₀ c₁ a.tests Ds hb.rows.1 hb.rows.2 hb.cols.1 hb.cols.2 d1
  rw [d2] at s
  refine ⟨ho, p, Curve.Little.good_mono s (fun i z f => (d3 i z f).symm) hP' le_rfl (Nat.mul_le_mul_right _ hP'), fun _ => hn, fun f => ?_⟩
  rcases Nat.eq_zero_or_pos k with k0 | k0
  · have e : a.flat = none := h0 k0
    change Exact (a.flat.getD _) _ _ _
    rw [e]
    have z : ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → B i z - A i z = 0 := fun i z f => by
      obtain ⟨M, q, l⟩ := p
      subst k0
      cases q with
      | refl _ => rw [← l i z f]; ring
    refine fun R hR => ⟨fun c => ?_, by simp⟩
    simp only [Option.getD_none, val_pure, Option.some.injEq]
    exact ⟨fun q i j hij => (z i j (hR.2 i j hij)).trans q, fun q => (z _ _ (hR.2 R.r₁ R.c₁ ⟨⟨le_rfl, hR.1.1⟩, le_rfl, hR.1.2⟩)).symm.trans (q R.r₁ R.c₁ ⟨⟨le_rfl, hR.1.1⟩, le_rfl, hR.1.2⟩)⟩
  · obtain ⟨t, e, g⟩ := hf f k0
    change Exact (a.flat.getD _) _ _ _
    rw [e]
    exact fun R hR => ⟨(g R hR).1, (g R hR).2.trans hκ⟩

end RangeLIS.Short.Leaf
