import RangeLIS.Curve.RMass

/-!
# One comparison from signed rectangles: `rectGood`

**Paper:** `lem:signed`, `lem:history`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Cold Vec Table VecGood TableGood vecGood tableGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

theorem rowsT_spec : ∀ rs : List Rect, (∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) →
    (∀ i j, since (rowsT rs).val i j = rectSum rs i j) ∧ (rowsT rs).val.length = 2 * rs.length ∧ (rowsT rs).cost = rs.length + 1
  | [], _ => ⟨fun _ _ => rfl, rfl, rfl⟩
  | x :: rs, h => by
    obtain ⟨h1, h2, h3⟩ := rowsT_spec rs fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨x1, x2⟩ := h x List.mem_cons_self
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have := h1 i j
      simp only [rowsT, val_bind, val_pure, since_cons, this, rectSum, List.map_cons, List.sum_cons]
      split_ifs <;> first | omega | (exfalso; omega)
    · simp only [rowsT, val_bind, val_pure, List.length_cons, h2]; omega
    · simp only [rowsT, cost_bind, cost_tick, cost_pure, h3, List.length_cons]; omega

theorem colsT_spec : ∀ rs : List Rect, (∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) →
    (∀ i j, since (colsT rs).val j i = rectSum rs i j) ∧ (colsT rs).val.length = 2 * rs.length ∧ (colsT rs).cost = rs.length + 1
  | [], _ => ⟨fun _ _ => rfl, rfl, rfl⟩
  | x :: rs, h => by
    obtain ⟨h1, h2, h3⟩ := colsT_spec rs fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨x1, x2⟩ := h x List.mem_cons_self
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have := h1 i j
      simp only [colsT, val_bind, val_pure, since_cons, this, rectSum, List.map_cons, List.sum_cons]
      split_ifs <;> first | omega | (exfalso; omega)
    · simp only [colsT, val_bind, val_pure, List.length_cons, h2]; omega
    · simp only [colsT, cost_bind, cost_tick, cost_pure, h3, List.length_cons]; omega

/-- The third sweep counts. -/
theorem since_count (N : List Place) {i j c₁ : ℤ} (hj : j ≤ c₁) :
    since (N.map fun x : Place => ((x.1, x.2.1, c₁, 1) : ℤ × Piece)) i j = (N.countP fun x => decide (x.1 ≤ i ∧ x.2.1 ≤ j) : ℕ) := by
  induction N with
  | nil => rfl
  | cons x N ih =>
    rw [List.map_cons, since_cons, ih, List.countP_cons]
    by_cases c : x.1 ≤ i ∧ x.2.1 ≤ j
    · rw [if_pos ⟨c.1, c.2, hj⟩, if_pos (by simpa using c)]; push_cast; ring
    · rw [if_neg fun h => c ⟨h.1, h.2.1⟩, if_neg (by simpa using c)]; push_cast; ring

/-- "By differences of prefix counts, without sign cancellation." -/
theorem inside_count (N : List Place) {a a' b b' : ℤ} (ha : a ≤ a') (hb : b ≤ b') : ((N.countP fun x => decide (x.1 ≤ a' ∧ x.2.1 ≤ b') : ℕ) : ℤ) - (N.countP fun x => decide (x.1 ≤ a' ∧ x.2.1 ≤ b) : ℕ) -
    (N.countP fun x => decide (x.1 ≤ a ∧ x.2.1 ≤ b') : ℕ) + (N.countP fun x => decide (x.1 ≤ a ∧ x.2.1 ≤ b) : ℕ) = inside N a a' b b' := by
  induction N with
  | nil => rfl
  | cons x N ih =>
    simp only [inside, List.countP_cons, decide_eq_true_eq] at ih ⊢
    push_cast
    split_ifs <;> first | omega | (exfalso; omega)

variable {P₁ P₂ : Price} {n : ℕ} {r₀ r₁ c₀ c₁ : ℤ}

/-- The price of one read or test. -/
def rectC (P₁ P₂ : Price) (n u : ℕ) : ℕ := 16 * P₁.unit n 0 + 4 * P₂.unit (4 * u) 0

theorem unit_grow (P : Price) {a b : ℕ} (h : a ≤ b) : P.unit a 0 ≤ P.unit b 0 := by
  unfold Price.unit; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (DynLIS.CubeBlock.K3.lg_mono h) _))

/-- The index is right, with its prices. -/
theorem rects_spec (h₁ : VecGood Vec.Is P₁) (h₂ : TableGood Table.Is P₂) (hr : r₀ ≤ r₁) (hn : r₁ - r₀ ≤ n) (hc : c₀ ≤ c₁) (hn' : c₁ - c₀ ≤ n) (rs : List Rect)
    (hrs : ∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) :
    let A := rectsT r₀ r₁ c₀ c₁ rs
    A.cost ≤ (12 * lg (4 * rs.length) + 14 + sweepF P₁ P₂ n (2 * rs.length) + sweepF P₁ P₂ n (4 * rs.length)) * (20 * rs.length + 10) ∧
      (∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → (A.val.readT p j).val = rectSum rs p j ∧ (A.val.readT p j).cost ≤ rectC P₁ P₂ n rs.length) ∧
      Exact A.val.testT (full r₀ r₁ c₀ c₁) (rectSum rs) (rectC P₁ P₂ n rs.length) := by
  obtain ⟨a1, a2, a3⟩ := rowsT_spec rs hrs
  obtain ⟨b1, b2, b3⟩ := colsT_spec rs hrs
  obtain ⟨m1, m2, m3, m4, m5⟩ := mixedT_spec rs hrs
  obtain ⟨s1, s2⟩ := sweep_spec h₁ h₂ hr hn hc hn' (rowsT rs).val
  obtain ⟨t1, t2⟩ := sweep_spec h₁ h₂ hc hn' hr hn (colsT rs).val
  obtain ⟨u1, u2⟩ := sweep_spec h₁ h₂ hr hn hc hn' ((mixedT rs).val.map fun x : Place => ((x.1, x.2.1, c₁, 1) : ℤ × Piece))
  rw [List.length_map] at u1 u2
  rw [a2] at s1 s2
  rw [b2] at t1 t2
  have p2 : P₂.unit (2 * rs.length) 0 ≤ P₂.unit (4 * rs.length) 0 := unit_grow P₂ (by omega)
  have p4 : P₂.unit (mixedT rs).val.length 0 ≤ P₂.unit (4 * rs.length) 0 := unit_grow P₂ m4
  have p5 : sweepF P₁ P₂ n (mixedT rs).val.length ≤ sweepF P₁ P₂ n (4 * rs.length) := by
    have := DynLIS.CubeBlock.K3.lg_mono m4; unfold sweepF; omega
  intro A
  have eA : A.val = ⟨(rSweepT r₀ r₁ c₀ c₁ (rowsT rs).val).val, (rSweepT c₀ c₁ r₀ r₁ (colsT rs).val).val,
      (rSweepT r₀ r₁ c₀ c₁ ((mixedT rs).val.map fun x : Place => ((x.1, x.2.1, c₁, 1) : ℤ × Piece))).val⟩ := by
    simp only [A, rectsT, val_bind, val_pure, val_mapL]
  have cA : A.cost = (rowsT rs).cost + ((rSweepT r₀ r₁ c₀ c₁ (rowsT rs).val).cost + ((colsT rs).cost + ((rSweepT c₀ c₁ r₀ r₁ (colsT rs).val).cost + ((mixedT rs).cost +
      ((mixedT rs).val.length + 1 + (rSweepT r₀ r₁ c₀ c₁ ((mixedT rs).val.map fun x : Place => ((x.1, x.2.1, c₁, 1) : ℤ × Piece))).cost))))) := by
    simp only [A, rectsT, cost_bind, cost_pure, val_mapL, cost_mapL, Nat.add_zero]
  refine ⟨?_, fun p j f => ?_, fun b hb => ?_⟩
  · rw [cA, a3, b3]
    set g := sweepF P₁ P₂ n (2 * rs.length)
    set g' := sweepF P₁ P₂ n (4 * rs.length)
    set l := 12 * lg (4 * rs.length) + 14 with hl
    have e1 := (Nat.mul_le_mul_left (sweepF P₁ P₂ n (mixedT rs).val.length) (Nat.succ_le_succ m4)).trans (Nat.mul_le_mul_right _ p5)
    have e2 : (l + g + g') * (20 * rs.length + 10) = l * (5 * rs.length + 3) + 2 * (g * (2 * rs.length + 1)) + g' * (4 * rs.length + 1) + l * (15 * rs.length + 7) + g * (16 * rs.length + 8) + g' * (16 * rs.length + 9) := by ring
    have e3 : 14 * (15 * rs.length + 7) ≤ l * (15 * rs.length + 7) := Nat.mul_le_mul_right _ (by omega)
    rw [e2]
    simp only [Nat.succ_eq_add_one] at e1
    omega
  · obtain ⟨f1, f2, f3⟩ := f
    simp only [full, BelowHalf.Meet.Shape.Row] at f1 f2 f3
    obtain ⟨W, w1, w2, w3⟩ := s1 p f1.1 (by omega)
    obtain ⟨g1, g2⟩ := getT_spec h₁ hn' w2 (i := j) f2 (by omega)
    rw [eA]
    simp only [RectIndex.readT, val_bind, cost_bind, w1]
    refine ⟨g1.trans (a1 p j), ?_⟩
    unfold rectC; omega
  · obtain ⟨⟨h1, h2⟩, hin⟩ := hb
    have k1 := hin b.r₁ b.c₁ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩
    have k2 := hin b.r₂ b.c₂ ⟨⟨h1, le_rfl⟩, h2, le_rfl⟩
    simp only [full, BelowHalf.Meet.Shape.Feas, BelowHalf.Meet.Shape.Row] at k1 k2
    obtain ⟨W, w1, w2, w3⟩ := s1 b.r₁ k1.1.1 (by omega)
    obtain ⟨U, v1, v2, v3⟩ := t1 b.c₁ k1.2.1 (by omega)
    obtain ⟨X, x1, x2, x3⟩ := u1 b.r₁ k1.1.1 (by omega)
    obtain ⟨Y, y1, y2, y3⟩ := u1 b.r₂ (by omega) (by omega)
    obtain ⟨f1, f2⟩ := flatT_stripe h₁ hn' w2 k1.2.1 h2 (by omega)
    obtain ⟨g1, g2⟩ := flatT_stripe h₁ hn v2 k1.1.1 h1 (by omega)
    obtain ⟨q1, q2⟩ := getT_spec h₁ hn' y2 (i := b.c₂) (by omega) (by omega)
    obtain ⟨q3, q4⟩ := getT_spec h₁ hn' y2 (i := b.c₁) (by omega) (by omega)
    obtain ⟨q5, q6⟩ := getT_spec h₁ hn' x2 (i := b.c₂) (by omega) (by omega)
    obtain ⟨q7, q8⟩ := getT_spec h₁ hn' x2 (i := b.c₁) (by omega) (by omega)
    obtain ⟨q9, q10⟩ := getT_spec h₁ hn' w2 (i := b.c₁) (by omega) (by omega)
    rw [since_count _ (by omega)] at q1 q3 q5 q7
    have cnt := inside_count (mixedT rs).val h1 h2
    have key := flat_iff m2 m3 h1 h2
    simp only [m1] at key
    simp only [a1] at f1 q9
    simp only [b1] at g1
    rw [eA]
    simp only [RectIndex.testT, val_bind, cost_bind, w1, v1, x1, y1, q1, q3, q5, q7, cnt]
    refine ⟨fun c => ?_, ?_⟩
    · rw [key c]
      by_cases t : (W.flatT b.c₁ b.c₂).val = true ∧ (U.flatT b.r₁ b.r₂).val = true ∧ (inside (mixedT rs).val b.r₁ b.r₂ b.c₁ b.c₂ : ℤ) = 0
      · rw [if_pos t]
        simp only [val_bind, val_pure, q9, Option.some.injEq]
        exact ⟨fun e => ⟨⟨f1.1 t.1, g1.1 t.2.1, by exact_mod_cast t.2.2⟩, e⟩, fun e => e.2⟩
      · rw [if_neg t]
        simp only [val_pure, reduceCtorEq, false_iff]
        exact fun e => t ⟨f1.2 e.1.1, g1.2 e.1.2.1, by exact_mod_cast e.1.2.2⟩
    · split_ifs
      · simp only [cost_bind, cost_pure]; unfold rectC; omega
      · simp only [cost_pure]; unfold rectC; omega

/-- **R1, one comparison.** -/
def rectGood : {P // RectGood P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₂, h₂⟩ := tableGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => 20 * (12 * lg (4 * n) + 14 + (12 * lg (2 * n) + 16 + 6 * P₁.unit n 0 + 3 * P₂.unit (2 * n) 0) + (12 * lg (4 * n) + 16 + 6 * P₁.unit n 0 + 3 * P₂.unit (4 * n) 0)) +
      (16 * P₁.unit n 0 + 4 * P₂.unit (4 * n) 0) := by cheap
  refine ⟨P, fun n r₀ r₁ c₀ c₁ rs hr hn hc hn' hrs => ?_⟩
  obtain ⟨g1, g2, g3⟩ := rects_spec h₁ h₂ hr hn hc hn' rs hrs
  have h := hP (n + rs.length) 0
  have u1 : P₁.unit n 0 ≤ P₁.unit (n + rs.length) 0 := unit_grow P₁ (by omega)
  have u2 : P₂.unit (2 * rs.length) 0 ≤ P₂.unit (2 * (n + rs.length)) 0 := unit_grow P₂ (by omega)
  have u3 : P₂.unit (4 * rs.length) 0 ≤ P₂.unit (4 * (n + rs.length)) 0 := unit_grow P₂ (by omega)
  have l1 : lg (2 * rs.length) ≤ lg (2 * (n + rs.length)) := DynLIS.CubeBlock.K3.lg_mono (by omega)
  have l2 : lg (4 * rs.length) ≤ lg (4 * (n + rs.length)) := DynLIS.CubeBlock.K3.lg_mono (by omega)
  beta_reduce at h
  refine ⟨?_, fun p j f => ⟨(g2 p j f).1, (g2 p j f).2.trans ?_⟩, fun b hb => ⟨(g3 b hb).1, (g3 b hb).2.trans ?_⟩⟩
  · refine g1.trans ?_
    have : (12 * lg (4 * rs.length) + 14 + sweepF P₁ P₂ n (2 * rs.length) + sweepF P₁ P₂ n (4 * rs.length)) * 20 ≤ P.unit (n + rs.length) 0 := by unfold sweepF; omega
    calc _ ≤ (12 * lg (4 * rs.length) + 14 + sweepF P₁ P₂ n (2 * rs.length) + sweepF P₁ P₂ n (4 * rs.length)) * (20 * (rs.length + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (12 * lg (4 * rs.length) + 14 + sweepF P₁ P₂ n (2 * rs.length) + sweepF P₁ P₂ n (4 * rs.length)) * 20 * (rs.length + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  · unfold rectC; omega
  · unfold rectC; omega

end RangeLIS.Curve
