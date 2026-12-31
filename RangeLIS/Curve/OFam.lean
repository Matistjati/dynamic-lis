import RangeLIS.Curve.OGroupGood
import RangeLIS.Curve.RRect

/-!
# O2, O3: the turned row is a physical row, and the direct store of a family

**Paper:** `lem:divider`, `lem:opening`.

* `backOk`, `backProfile`: "The product at the end of this row therefore gives `q_s(x)`".
* `famGood`: "one interval per drop, with roots indexed by drop name. This is an independent direct representation": one persistent sweep (`sweep_spec` of R1).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Vec tableGood vecGood)
open RangeLIS.PaperText.Below
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-! ### The turned row -/

theorem Turned.mono {Z : Low} {g' : ℕ} {cut' : ℕ → ℤ} (h : Turned Z g' cut') {k : ℕ} (hk : k ≤ g') : cut' 0 ≤ cut' k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega)).trans (h.cuts k (by omega))

theorem backOk : BackOk := fun Z g' cut' hZ hT =>
  { one := turn_one hZ.one
    run := turn_okRun hZ.run
    cuts := hT.cuts
    names := fun _ _ => le_rfl
    begun := fun k hk _ _ _ => hT.mono hk
    order := fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩
    labels := fun i _ _ => ⟨le_rfl, by have := hZ.order.1; show (0 : ℤ) ≤ Z.μ - Z.a; omega⟩
    west := fun _ _ _ => le_rfl }

theorem back_pts (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ) (s : Bool) : (Z.back g' cut').pts s = turn 0 Z.μ (Z.pts s) := by
  cases s
  · rfl
  · exact (turn_run Z.es Z.P).symm

theorem backProfile : BackProfile := fun Z g' cut' hZ hT s x h1 h2 => by
  show (ch (Z.pts s) (Z.cut 0, min x Z.μ) (Z.cut Z.g, Z.μ) : ℤ) = ch ((Z.back g' cut').pts s) (cut' 0, 0) (cut' g', Z.μ - x)
  rw [back_pts, hT.first, hT.last, min_eq_left h2, ← ch_turn (X := 0) (n := Z.μ)]
  simp only [turnV, zero_sub, sub_self]

/-! ### The direct store -/

theorem since_append (E E' : List (ℤ × Piece)) (i j : ℤ) : since (E ++ E') i j = since E i j + since E' i j := by
  unfold since; rw [List.map_append, List.sum_append]

theorem since_rises {a e : ℤ} (L : List ℤ) {i x : ℤ} (hi : a ≤ i) (hx : x ≤ e) : since (L.map fun y => ((a, y, e, 1) : ℤ × Piece)) i x = (L.countP fun y => decide (y ≤ x) : ℕ) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.map_cons, since_cons, ih, List.countP_cons]
    by_cases h : y ≤ x <;> simp [h, hi, hx]; ring

theorem since_drops {d : ℤ} (L : List (ℤ × ℤ)) {i x : ℤ} (hx : d ≤ x) : since (L.map fun p => ((p.1, d, p.2, -1) : ℤ × Piece)) i x = -(L.countP fun p => decide (p.1 ≤ i ∧ x ≤ p.2) : ℕ) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, since_cons, ih, List.countP_cons]
    by_cases h : p.1 ≤ i ∧ x ≤ p.2
    · simp [h, hx]
    · have h' : ¬ (p.1 ≤ i ∧ d ≤ x ∧ x ≤ p.2) := fun c => h ⟨c.1, c.2.2⟩
      simp only [h', ite_false, h, decide_false, Bool.false_eq_true]; simp

theorem stair_since {a n₁ d e : ℤ} {S : Stair} {i x : ℤ} (h1 : a ≤ i) (h3 : d ≤ x) (h4 : x ≤ e) :
    since (stairT a d e S).val i x = S.val i x ∧ (stairT a d e S).val.length = S.size + 1 ∧ (stairT a d e S).cost = 2 * S.rises.length + S.drops.length + 3 := by
  have ev : (stairT a d e S).val = (a, d, e, S.base) :: ((S.rises.map fun y => ((a, y, e, 1) : ℤ × Piece)) ++ S.drops.map fun p => ((p.1, d, p.2, -1) : ℤ × Piece)) := by
    simp only [stairT, val_bind, val_pure, val_mapL, val_appendL]
  refine ⟨?_, ?_, ?_⟩
  · rw [ev, since_cons, since_append, since_rises _ h1 h4, since_drops _ h3, ite_eq_left ⟨h1, h3, h4⟩]
    unfold Stair.val; ring
  · rw [ev]; simp [Stair.size]
  · simp only [stairT, cost_bind, cost_pure, val_mapL, cost_mapL, cost_appendL, List.length_map]; ring

/-- Rises lie on different sites. -/
theorem sites_length : ∀ (L : List ℤ) (d e : ℤ), d ≤ e → L.Pairwise (· < ·) → (∀ y ∈ L, d < y ∧ y ≤ e) → (L.length : ℤ) ≤ e - d
  | [], d, e, h, _, _ => by simpa using h
  | y :: L, d, e, _, h1, h2 => by
    obtain ⟨l1, l2⟩ := List.pairwise_cons.1 h1
    obtain ⟨p1, p2⟩ := h2 y List.mem_cons_self
    have := sites_length L y e p2 l2 fun z hz => ⟨l1 z hz, (h2 z (List.mem_cons_of_mem _ hz)).2⟩
    rw [List.length_cons]; push_cast; omega

theorem Stair.Is.size_le {S : Stair} {a n₁ d e : ℤ} {dr : ℤ → Prop} {F : Mat} (h : S.Is a n₁ d e dr F) (ha : a ≤ n₁) (hd : d ≤ e) {n : ℕ} (hn : n₁ - a ≤ n) (hn' : e - d ≤ n) : S.size ≤ 2 * n := by
  have h1 := sites_length _ d e hd h.rises.1 h.rises.2
  have h2 := sorted_length S.drops a n₁ ha h.drops.1 fun p hp => ((h.names p.1).2 ⟨p.2, hp⟩).1
  unfold Stair.size; omega

/-- **The direct store of a family.** -/
noncomputable def famGood : {P // FamGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n _ => (12 * lg (2 * n + 1) + 16 + 6 * vecGood.1.unit n 0 + 3 * tableGood.1.unit (2 * n + 1) 0) * 2 + (vecGood.1.unit n 0 + tableGood.1.unit (2 * n + 1) 0) + vecGood.1.unit n 0 + 3 := by cheap
  refine ⟨P, fun n a n₁ d e dr F S ha hn hd hn' hS => ?_⟩
  have hp := hP n 0
  beta_reduce at hp
  have hs := hS.size_le ha hd hn hn'
  have hl := (stair_since (n₁ := n₁) (S := S) (le_refl a) (le_refl d) hd).2
  obtain ⟨s1, s2⟩ := sweep_spec vecGood.2 tableGood.2 ha hn hd hn' (stairT a d e S).val
  rw [hl.1] at s1 s2
  have u : tableGood.1.unit (S.size + 1) 0 ≤ tableGood.1.unit (2 * n + 1) 0 := unit_grow _ (by omega)
  have l : lg (S.size + 1) ≤ lg (2 * n + 1) := DynLIS.CubeBlock.K3.lg_mono (by omega)
  constructor
  · intro i x f
    obtain ⟨⟨i1, i2⟩, x1, x2⟩ := feas_full.1 f
    obtain ⟨W, w1, w2, w3⟩ := s1 i i1 i2
    obtain ⟨g1, g2⟩ := getT_spec vecGood.2 hn' w2 x1 x2
    have w1' : ((famT a n₁ d e S).val.atT i).val = some W := w1
    have w3' : ((famT a n₁ d e S).val.atT i).cost ≤ _ := w3
    constructor
    · show (match ((famT a n₁ d e S).val.atT i).val with | none => (pure 0 : Steps ℤ) | some W => W.getT x).val = _
      rw [w1']
      exact g1.trans ((stair_since (n₁ := n₁) i1 x1 x2).1.trans (hS.val i x i1 i2 x1 x2).symm)
    · show ((famT a n₁ d e S).val.atT i).cost + (match ((famT a n₁ d e S).val.atT i).val with | none => (pure 0 : Steps ℤ) | some W => W.getT x).cost ≤ _
      rw [w1']
      show _ + (W.getT x).cost ≤ _
      omega
  · show (stairT a d e S).cost + (rSweepT a n₁ d e (stairT a d e S).val).cost ≤ _
    have c : sweepF vecGood.1 tableGood.1 n (S.size + 1) * 2 + 3 ≤ P.unit n 0 := by unfold sweepF; omega
    have c1 := hl.2
    have c2 : 2 * S.rises.length + S.drops.length + 3 ≤ 3 * (S.size + 1) := by unfold Stair.size; omega
    calc _ ≤ 3 * (S.size + 1) + sweepF vecGood.1 tableGood.1 n (S.size + 1) * (2 * (S.size + 1)) := by
          refine Nat.add_le_add (by omega) (s2.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = (sweepF vecGood.1 tableGood.1 n (S.size + 1) * 2 + 3) * (S.size + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ c

end RangeLIS.Curve.Low
