import RangeLIS.Short.LegRectsRows

/-!
# Static scores of sources, part 4: the sum over the rows

**Paper (short proof):** `lem:static-index` (b): "The sum over `i` is `F_p(h_+) + 2 ∑ F_{i-1}(h_i) ≤ 2m`", and "Row `i` is … all differences up to `i`".
-/

set_option autoImplicit false

namespace RangeLIS.Short.LegRects

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (Rect Piece Entry rectSum rectSum_append)
open RangeLIS.BelowHalf.Store (runs FindGood)
open DynLIS.CubeOuter (Price)

variable {F : Mat} {h : ℤ → ℤ} {N : ℤ → ℕ} {i₀ i₁ c₀ c₁ : ℤ} {read : Entry} {P : Price} {n κ : ℕ}

/-- The list has the heights of the rows `i … i₁`. -/
def Hts (h : ℤ → ℤ) (i₁ : ℤ) : ℤ → List ℤ → Prop
  | i, [] => i = i₁ + 1
  | i, x :: hs => i ≤ i₁ ∧ x = h i ∧ Hts h i₁ (i + 1) hs

/-- A rectangle `[i,p] × [z,h_+]` with a sign, `i` from `j` on. -/
def Proper (j i₁ c₀ c₁ : ℤ) (x : Rect) : Prop := (j ≤ x.1.r₁ ∧ x.1.r₁ ≤ x.1.r₂ ∧ x.1.r₂ = i₁) ∧ (c₀ ≤ x.1.c₁ ∧ x.1.c₁ ≤ x.1.c₂ ∧ x.1.c₂ = c₁) ∧ (x.2 = 1 ∨ x.2 = -1)

theorem Fam.mono (H : Fam F h N i₀ i₁ c₀ c₁) {i j : ℤ} (a : i₀ ≤ i) (e : i ≤ j) : j ≤ i₁ → h i ≤ h j := by
  induction j, e using Int.leInduction with
  | base => exact fun _ => le_rfl
  | succ j hj ih =>
    intro b
    have := H.up (j + 1) (by omega) b
    rw [add_sub_cancel_right] at this
    exact (ih (by omega)).trans this.le

/-- The price of one row and of one step. -/
def rowC (P : Price) (n κ : ℕ) : ℕ := P.unit n (2 * κ) + 2 * κ + 4

theorem rows_spec (hP : FindGood P) (H : Fam F h N i₀ i₁ c₀ c₁) (hn : c₁ - c₀ ≤ n) (hr : Reads read F h i₀ i₁ c₁ κ) : ∀ (hs : List ℤ) (i : ℤ), i₀ < i → i ≤ i₁ + 1 → Hts h i₁ i hs →
    let r := rowsT read i₁ c₁ i (h (i - 1)) hs
    (∀ x ∈ r.val, Proper i i₁ c₀ c₁ x) ∧ (r.val.length : ℤ) + F (i - 1) c₁ ≤ 2 * N (h (i - 1)) ∧ r.cost ≤ rowC P n κ * (r.val.length + 4 * hs.length + 1) ∧
      ∀ p z, z ≤ c₁ → rectSum r.val p z = if i ≤ p ∧ p ≤ i₁ then F p z - F (i - 1) z else 0
  | [], i, h0, h1, e => by
    intro r
    simp only [Hts] at e
    have f := H.few (i - 1) c₁ (by omega) (by omega) (H.ends (i - 1) (by omega) (by omega)).2 le_rfl
    refine ⟨by simp [r, rowsT], ?_, ?_, fun p z _ => ?_⟩
    · simp only [r, rowsT, val_bind, val_pure, List.length_nil]; push_cast; omega
    · simp only [r, rowsT, rowC, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_nil]; omega
    · rw [if_neg (by omega)]; rfl
  | x :: hs, i, h0, _, ⟨h1, e, e'⟩ => by
    subst e
    obtain ⟨R1, R2, R3, R4⟩ := rows_spec hP H hn hr hs (i + 1) (by omega) (by omega) e'
    rw [add_sub_cancel_right] at R1 R2 R3 R4
    have u := H.up i h0 h1
    have E0 := H.ends (i - 1) (by omega) (by omega)
    have E1 := H.ends i (by omega) h1
    have dv := fun z a b => diffT_val H hr h0 h1 (z := z) a b
    obtain ⟨A1, A2, A3, A4⟩ := part_spec (i := i) (i₁ := i₁) (κ := 2 * κ) hP u.le E1.2 (by omega : h i - h (i - 1) ≤ n) (falls H h0 h1) fun z a b => dv z a (b.trans E1.2)
    obtain ⟨B1, B2, B3, B4⟩ := part_spec (i := i) (i₁ := i₁) (κ := 2 * κ) hP E1.2 le_rfl (by omega : c₁ - h i ≤ n) (rises H h0 h1) fun z a b => dv z (u.le.trans a) b
    have V := dv (h i) u.le E1.2
    have z1 := H.zero i (h i) (by omega) h1 le_rfl
    have few := H.few (i - 1) (h i) (by omega) (by omega) u.le E1.2
    intro r
    obtain ⟨sA, hA⟩ : ∃ s, s = stepsT i i₁ c₁ 0 (runs (diffT read i (h i)) (h i) (h (i - 1))).val := ⟨_, rfl⟩
    obtain ⟨sB, hB⟩ : ∃ s, s = stepsT i i₁ c₁ (dif F i (h i)) (runs (diffT read i (h i)) c₁ (h i)).val := ⟨_, rfl⟩
    rw [← hA] at A1 A2 A3 A4
    rw [← hB] at B1 B2 B3 B4
    have ev : r.val = sA.val ++ (sB.val ++ (rowsT read i₁ c₁ (i + 1) (h i) hs).val) := by
      simp only [r, rowsT, val_bind, val_appendL, V.1, ← hA, ← hB]
    have ec : r.cost = 1 + ((runs (diffT read i (h i)) (h i) (h (i - 1))).cost + (sA.cost + ((diffT read i (h i) (h i)).cost + ((runs (diffT read i (h i)) c₁ (h i)).cost + (sB.cost +
        ((rowsT read i₁ c₁ (i + 1) (h i) hs).cost + ((sB.val.length + 1) + (sA.val.length + 1)))))))) := by
      simp only [r, rowsT, cost_bind, cost_tick, cost_appendL, V.1, ← hA, ← hB]
    generalize rowsT read i₁ c₁ (i + 1) (h i) hs = rest at R1 R2 R3 R4 ev ec
    unfold dif at A2 B2 A4 B4
    refine ⟨fun x hx => ?_, ?_, ?_, fun p z hz => ?_⟩
    · rw [ev] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := A1 x hx
        exact ⟨by omega, by omega, Or.inr a5⟩
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := B1 x hx
          exact ⟨by omega, by omega, Or.inl a5⟩
        · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := R1 x hx
          exact ⟨by omega, a4, a5⟩
    · rw [ev, List.length_append, List.length_append]; push_cast; omega
    · rw [ec, ev, List.length_append, List.length_append, List.length_cons]
      have V2 := V.2
      have k : rowC P n κ * (sA.val.length + (sB.val.length + rest.val.length) + 4 * (hs.length + 1) + 1) =
          (P.unit n (2 * κ) + 1) * (sA.val.length + 2) + (P.unit n (2 * κ) + 1) * (sB.val.length + 2) + (2 * κ + 3) * (sA.val.length + sB.val.length + 4) + rowC P n κ * (rest.val.length + 4 * hs.length + 1) := by
        unfold rowC; ring
      have k' : 2 * κ + sA.val.length + sB.val.length + 3 ≤ (2 * κ + 3) * (sA.val.length + sB.val.length + 4) := by nlinarith
      omega
    · rw [ev, rectSum_append, rectSum_append, A4 p z hz, B4 p z hz, R4 p z hz, min_eq_left hz]
      by_cases q : i ≤ p ∧ p ≤ i₁
      · have z2 : z ≤ h (i - 1) → F (i - 1) z = 0 := H.zero (i - 1) z (by omega) (by omega)
        have z3 : z ≤ h i → F i z = 0 := H.zero i z (by omega) h1
        have m := H.mono (i := i) (j := p) (by omega) q.1 q.2
        have z4 : z ≤ h p → F p z = 0 := H.zero p z (by omega) q.2
        have tail : (if i + 1 ≤ p ∧ p ≤ i₁ then F p z - F i z else 0) = F p z - F i z := by
          split_ifs with w
          · rfl
          · obtain rfl : p = i := by omega
            simp
        rw [tail, if_pos q]
        by_cases c1 : h (i - 1) ≤ z
        · by_cases c2 : h i ≤ z
          · rw [if_pos ⟨q, c1⟩, if_pos ⟨q, c2⟩, min_eq_right c2]; ring
          · rw [if_pos ⟨q, c1⟩, if_neg (fun w => c2 w.2), min_eq_left (by omega)]; ring
        · rw [if_neg (fun w => c1 w.2), if_neg (fun w => c1 (u.le.trans w.2)), z2 (by omega), z3 (by omega)]; ring
      · rw [if_neg (fun w => q w.1), if_neg (fun w => q w.1), if_neg (by omega), if_neg q]; rfl

/-- **All rows**: at most `2 N(h_1)` rectangles. -/
theorem fam_spec (hP : FindGood P) (H : Fam F h N i₀ i₁ c₀ c₁) (hn : c₁ - c₀ ≤ n) (hr : Reads read F h i₀ i₁ c₁ κ) {hs : List ℤ} (e : Hts h i₁ i₀ hs) (m : ℕ) (hm : ∀ z, N z ≤ m) :
    let r := famT read i₀ i₁ c₁ hs
    (∀ x ∈ r.val, Proper i₀ i₁ c₀ c₁ x) ∧ r.val.length ≤ 2 * m ∧ r.cost ≤ rowC P n κ * (2 * m + 4 * hs.length + 1) ∧
      ∀ p z, i₀ ≤ p → p ≤ i₁ → z ≤ c₁ → rectSum r.val p z = F p z := by
  cases hs with
  | nil =>
    simp only [Hts] at e
    refine ⟨by simp [famT], by simp [famT], ?_, fun p z a b => by omega⟩
    simp only [famT, rowC, cost_bind, cost_tick, cost_pure, List.length_nil]; nlinarith
  | cons x hs =>
    obtain ⟨h1, rfl, e'⟩ := e
    have E1 := H.ends i₀ le_rfl h1
    obtain ⟨R1, R2, R3, R4⟩ := rows_spec hP H hn hr hs (i₀ + 1) (by omega) (by omega) e'
    rw [add_sub_cancel_right] at R1 R2 R3 R4
    have mv : Moves1 1 (F i₀) 0 (h i₀) c₁ := ⟨Or.inl rfl, Or.inl (H.zero i₀ _ le_rfl h1 le_rfl), fun z a b => H.step i₀ z le_rfl h1 a b⟩
    have uu : P.unit n κ ≤ P.unit n (2 * κ) := DynLIS.CubeBlock.K3.unit_mono P le_rfl (by omega)
    obtain ⟨B1, B2, B3, B4⟩ := part_spec (i := i₀) (i₁ := i₁) hP E1.2 le_rfl (by omega : c₁ - h i₀ ≤ n) mv fun z a b => hr i₀ z le_rfl h1 a b
    obtain ⟨sB, hB⟩ : ∃ s, s = stepsT i₀ i₁ c₁ 0 (runs (read i₀) c₁ (h i₀)).val := ⟨_, rfl⟩
    rw [← hB] at B1 B2 B3 B4
    intro r
    have ev : r.val = sB.val ++ (rowsT read i₁ c₁ (i₀ + 1) (h i₀) hs).val := by simp only [r, famT, val_bind, val_appendL, ← hB]
    have ec : r.cost = (runs (read i₀) c₁ (h i₀)).cost + (sB.cost + ((rowsT read i₁ c₁ (i₀ + 1) (h i₀) hs).cost + (sB.val.length + 1))) := by
      simp only [r, famT, cost_bind, cost_appendL, ← hB]
    generalize rowsT read i₁ c₁ (i₀ + 1) (h i₀) hs = rest at R1 R2 R3 R4 ev ec
    have M := hm (h i₀)
    have len : sB.val.length + rest.val.length ≤ 2 * m := by omega
    refine ⟨fun x hx => ?_, by rw [ev, List.length_append]; exact len, ?_, fun p z a b hz => ?_⟩
    · rw [ev] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := B1 x hx
        exact ⟨by omega, by omega, Or.inl a5⟩
      · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := R1 x hx
        exact ⟨by omega, a4, a5⟩
    · rw [ec, List.length_cons]
      have k : (P.unit n κ + 1) * (sB.val.length + 2) ≤ (P.unit n (2 * κ) + 1) * (sB.val.length + 2) := Nat.mul_le_mul_right _ (by omega)
      have k1 : rowC P n κ * (sB.val.length + rest.val.length + 4 * (hs.length + 1) + 1) ≤ rowC P n κ * (2 * m + 4 * (hs.length + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      have k2 : rowC P n κ * (sB.val.length + rest.val.length + 4 * (hs.length + 1) + 1) =
          (P.unit n (2 * κ) + 1) * (sB.val.length + 2) + (P.unit n (2 * κ) + 1) * 2 + (2 * κ + 3) * (sB.val.length + 4) + rowC P n κ * (rest.val.length + 4 * hs.length + 1) := by unfold rowC; ring
      have k3 : sB.val.length + 1 ≤ (2 * κ + 3) * (sB.val.length + 4) := by nlinarith
      omega
    · rw [ev, rectSum_append, B4 p z hz, R4 p z hz, min_eq_left hz]
      have m0 := H.mono (i := i₀) (j := p) le_rfl a b
      have z3 : z ≤ h i₀ → F i₀ z = 0 := H.zero i₀ z le_rfl h1
      have z4 : z ≤ h p → F p z = 0 := H.zero p z a b
      have tail : (if i₀ + 1 ≤ p ∧ p ≤ i₁ then F p z - F i₀ z else 0) = F p z - F i₀ z := by
        split_ifs with w
        · rfl
        · obtain rfl : p = i₀ := by omega
          simp
      rw [tail]
      by_cases c : h i₀ ≤ z
      · rw [if_pos ⟨⟨a, b⟩, c⟩]; ring
      · rw [if_neg (fun w => c w.2), z3 (by omega), z4 (by omega)]; ring

end RangeLIS.Short.LegRects
