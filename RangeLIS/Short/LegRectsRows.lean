import RangeLIS.Short.LegRectsSteps

/-!
# Static scores of sources, part 3: all rows

**Paper (short proof):** `lem:static-index` (b).

`Fam`: what the proof uses of the scores.  `N z`: the number of points higher than `z`.  "`F_{i-1}(h_i)` counts only points with heights in `(h_{i-1},h_i]`" is `Fam.few`.  The sum of the text is found from the last row to the first: the rows from `i` on give at most `2 N(h_{i-1}) - F_{i-1}(h_+)` rectangles.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LegRects

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (Rect Piece Entry rectSum rectSum_append)
open RangeLIS.BelowHalf.Store (Splits runs Mono findGood FindGood)
open DynLIS.CubeOuter (Price lg)

/-- The extended scores `F i` of the names `i₀ … i₁` with the heights `h i`, on the columns up to `c₁`. -/
structure Fam (F : Mat) (h : ℤ → ℤ) (N : ℤ → ℕ) (i₀ i₁ c₀ c₁ : ℤ) : Prop where
  ends : ∀ i, i₀ ≤ i → i ≤ i₁ → c₀ ≤ h i ∧ h i ≤ c₁
  up : ∀ i, i₀ < i → i ≤ i₁ → h (i - 1) < h i
  zero : ∀ i z, i₀ ≤ i → i ≤ i₁ → z ≤ h i → F i z = 0
  step : ∀ i z, i₀ ≤ i → i ≤ i₁ → h i ≤ z → z < c₁ → F i (z + 1) = F i z ∨ F i (z + 1) = F i z + 1
  /-- "From `h_i` on it rises weakly, by lem:cut-monge." -/
  cross : ∀ i z, i₀ < i → i ≤ i₁ → h i ≤ z → z < c₁ → F i z - F (i - 1) z ≤ F i (z + 1) - F (i - 1) (z + 1)
  few : ∀ i z, i₀ ≤ i → i ≤ i₁ → h i ≤ z → z ≤ c₁ → F i z + N z ≤ N (h i)

variable {F : Mat} {h : ℤ → ℤ} {N : ℤ → ℕ} {i₀ i₁ c₀ c₁ : ℤ}

/-- The reads of `F i z` for `h i ≤ z`. -/
def Reads (read : Entry) (F : Mat) (h : ℤ → ℤ) (i₀ i₁ c₁ : ℤ) (κ : ℕ) : Prop := ∀ i z, i₀ ≤ i → i ≤ i₁ → h i ≤ z → z ≤ c₁ → (read i z).val = F i z ∧ (read i z).cost ≤ κ

theorem moves_le {g : ℤ → ℤ} {l hi σ v : ℤ} (m : Moves1 σ g v l hi) {i j : ℤ} (a : l ≤ i) (h : i ≤ j) (b : j ≤ hi) : 0 ≤ σ * (g j - g i) := by
  induction j, h using Int.leInduction with
  | base => simp
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := m.step j (by omega) (by omega)
    rcases m.sign with e | e <;> subst e <;> omega

theorem mono_steps {g : ℤ → ℤ} {l hi σ v : ℤ} (m : Moves1 σ g v l hi) : Mono g l hi := by
  rcases m.sign with e | e
  · exact Or.inl fun i j a b c => by have := moves_le m a b c; rw [e] at this; omega
  · exact Or.inr fun i j a b c => by have := moves_le m a b c; rw [e] at this; omega

/-- One monotone part: its runs and its steps, with the price `U` for each step. -/
theorem part_spec {P : Price} (hP : FindGood P) {n κ : ℕ} {g : ℤ → ℤ} {q : ℤ → Steps ℤ} {i l hi σ v : ℤ} (hl : l ≤ hi) (hh : hi ≤ c₁) (hn : hi - l ≤ n) (m : Moves1 σ g v l hi)
    (hq : ∀ z, l ≤ z → z ≤ hi → (q z).val = g z ∧ (q z).cost ≤ κ) :
    let R := runs q hi l
    let s := stepsT i i₁ c₁ v R.val
    (∀ x ∈ s.val, (x.1.r₁ = i ∧ x.1.r₂ = i₁ ∧ x.1.c₂ = c₁) ∧ (l ≤ x.1.c₁ ∧ x.1.c₁ ≤ hi) ∧ x.2 = σ) ∧
      (s.val.length : ℤ) = σ * (g hi - v) ∧ R.cost + s.cost ≤ (P.unit n κ + 1) * (s.val.length + 2) ∧
      ∀ p z, z ≤ c₁ → rectSum s.val p z = if (i ≤ p ∧ p ≤ i₁) ∧ l ≤ z then g (min z hi) - v else 0 := by
  intro R s
  have mg := mono_steps m
  have mq : Mono (fun z => (q z).val) l hi := by
    rcases mg with mg | mg
    · exact Or.inl fun a b h1 h2 h3 => by beta_reduce; rw [(hq a h1 (h2.trans h3)).1, (hq b (h1.trans h2) h3).1]; exact mg a b h1 h2 h3
    · exact Or.inr fun a b h1 h2 h3 => by beta_reduce; rw [(hq a h1 (h2.trans h3)).1, (hq b (h1.trans h2) h3).1]; exact mg a b h1 h2 h3
  obtain ⟨V, hV⟩ : ∃ V, V = Finset.Icc (min (g l) (g hi)) (max (g l) (g hi)) := ⟨_, rfl⟩
  obtain ⟨f1, f2, f3⟩ := (hP n κ l hi hn).2.2 q V mq fun z h1 h2 => ⟨by
    rw [(hq z h1 h2).1, hV, Finset.mem_Icc]
    rcases mg with mg | mg
    · have := mg l z le_rfl h1 h2; have := mg z hi h1 h2 le_rfl; omega
    · have := mg l z le_rfl h1 h2; have := mg z hi h1 h2 le_rfl; omega, (hq z h1 h2).2⟩
  have f1' : Splits g hi l R.val := Curve.splits_congr (fun z h1 h2 => (hq z h1 h2).1.symm) f1
  obtain ⟨s1, s2, s3, s4⟩ := stepsT_spec (i := i) (i₁ := i₁) hh R.val v l f1' hl m
  have card : V.card ≤ s.val.length + 1 := by
    have e : (s.val.length : ℤ) = σ * (g hi - v) := s2
    have le := moves_le m le_rfl hl le_rfl
    rw [hV, Int.card_Icc]
    rcases m.sign with q | q <;> subst q <;> obtain w | w := m.first <;> omega
  refine ⟨s1, s2, ?_, s4⟩
  rw [s3]
  have k1 : P.unit n κ * (V.card + 1) ≤ P.unit n κ * (s.val.length + 2) := Nat.mul_le_mul_left _ (by omega)
  have f2' : R.val.length ≤ V.card := f2
  have f3' : R.cost ≤ P.unit n κ * (V.card + 1) := f3
  rw [Nat.add_mul]; omega

/-- "`F_i - F_{i-1}`" on `[h_{i-1}, h_+]`. -/
def dif (F : Mat) (i z : ℤ) : ℤ := F i z - F (i - 1) z

theorem diffT_val {read : Entry} {κ : ℕ} (H : Fam F h N i₀ i₁ c₀ c₁) (hr : Reads read F h i₀ i₁ c₁ κ) {i z : ℤ} (h0 : i₀ < i) (h1 : i ≤ i₁) (h2 : h (i - 1) ≤ z) (h3 : z ≤ c₁) :
    (diffT read i (h i) z).val = dif F i z ∧ (diffT read i (h i) z).cost ≤ 2 * κ := by
  obtain ⟨a1, a2⟩ := hr (i - 1) z (by omega) (by omega) h2 h3
  unfold diffT dif
  by_cases c : z < h i
  · have := H.zero i z (by omega) h1 c.le
    simp only [val_bind, cost_bind, if_pos c, val_pure, cost_pure, a1]
    exact ⟨by omega, by omega⟩
  · obtain ⟨b1, b2⟩ := hr i z (by omega) h1 (by omega) h3
    simp only [val_bind, cost_bind, if_neg c, val_pure, cost_pure, a1, b1]
    exact ⟨trivial, by omega⟩

theorem falls (H : Fam F h N i₀ i₁ c₀ c₁) {i : ℤ} (h0 : i₀ < i) (h1 : i ≤ i₁) : Moves1 (-1) (dif F i) 0 (h (i - 1)) (h i) := by
  have u := H.up i h0 h1
  refine ⟨Or.inr rfl, Or.inl ?_, fun z a b => ?_⟩
  · unfold dif; rw [H.zero i _ (by omega) h1 u.le, H.zero (i - 1) _ (by omega) (by omega) le_rfl]; rfl
  · have := H.step (i - 1) z (by omega) (by omega) a (by have := (H.ends i (by omega) h1).2; omega)
    unfold dif; rw [H.zero i _ (by omega) h1 b.le, H.zero i (z + 1) (by omega) h1 (by omega)]; omega

theorem rises (H : Fam F h N i₀ i₁ c₀ c₁) {i : ℤ} (h0 : i₀ < i) (h1 : i ≤ i₁) : Moves1 1 (dif F i) (dif F i (h i)) (h i) c₁ := by
  have u := H.up i h0 h1
  refine ⟨Or.inl rfl, Or.inl rfl, fun z a b => ?_⟩
  have := H.step (i - 1) z (by omega) (by omega) (by omega) b
  have := H.step i z (by omega) h1 a b
  have := H.cross i z h0 h1 a b
  unfold dif; omega

end RangeLIS.Short.LegRects
