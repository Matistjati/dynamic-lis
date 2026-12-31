module

public import RangeLIS.BelowHalf.LiveContracts
public import RangeLIS.BelowHalf.StoreFind

/-!
# Part 5: reading one version (`span`, `tied`, `ask` of `LiveDefs.lean`)

* `Fr`: what never changes. `Sees`: the readers `m`, `g` of a matrix and of its maxima are right. `Rows I K p q`: `I` reads the ends `[p, q)` of all rows.
* `span_spec`: from any minimizer of a row, the ends of all of them. `tied_spec`: the rows with a minimizer at `x`. `ask_spec`: the maximum and both extreme winners.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Down)

/-- The cost of two searches whose tests take `K` steps. -/
def two (n K : ℕ) : ℕ := 2 * (lg n * (K + 1) + 1)

/-- The axes of `B` are those of `S`, and have at most `n + 1` members. -/
structure Fr (B : Base) (n κ : ℕ) (S : Shape) : Prop where
  shape : S = B.shape S.adm
  some : B.lo ≤ B.hi
  begins : B.x0 = S.adm B.lo
  good : S.Good
  adm : ∀ z, S.Row z → (B.adm z).val = S.adm z ∧ (B.adm z).cost ≤ κ
  rows : B.hi - B.lo ≤ n
  args : B.x1 - B.x0 ≤ n

variable {B : Base} {n κ K : ℕ} {S : Shape} {M : Mat} {b G p q : ℤ → ℤ} {m : ℤ → ℤ → Steps ℤ} {g : ℤ → Steps ℤ} {I : ℤ → Steps (ℤ × ℤ)}

namespace Fr

variable (F : Fr B n κ S)
include F

theorem lo_eq : S.lo = B.lo := by rw [F.shape]; rfl
theorem hi_eq : S.hi = B.hi + 1 := by rw [F.shape]; rfl
theorem stop_eq : S.stop = B.x1 + 1 := by rw [F.shape]; rfl

theorem row {z : ℤ} : S.Row z ↔ B.lo ≤ z ∧ z ≤ B.hi := by unfold Shape.Row; rw [F.lo_eq, F.hi_eq]; omega
theorem col {x : ℤ} : S.Col x ↔ B.x0 ≤ x ∧ x ≤ B.x1 := by unfold Shape.Col; rw [F.lo_eq, F.stop_eq, F.begins]; omega
theorem feas {z x : ℤ} : S.Feas z x ↔ S.Row z ∧ S.adm z ≤ x ∧ x ≤ B.x1 := by unfold Shape.Feas; rw [F.stop_eq]; constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by omega⟩
theorem ne : S.lo ≤ S.hi := by rw [F.lo_eq, F.hi_eq]; have := F.some; omega

theorem from_x0 {z : ℤ} (hz : S.Row z) : B.x0 ≤ S.adm z := by
  rw [F.begins, ← F.lo_eq]
  exact F.good.mono _ _ ⟨le_rfl, hz.1.trans_lt hz.2⟩ hz hz.1

end Fr

/-- The readers of the matrix `M` and of its maxima `G` are right. -/
structure Sees (S : Shape) (κ K : ℕ) (M : Mat) (G : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ) (g : ℤ → Steps ℤ) : Prop where
  mat : ReadsMat m κ S M
  top : ∀ x, S.Col x → (g x).val = G x ∧ (g x).cost ≤ K

/-- `I` reads the ends of the minimizers of every row. -/
structure Rows (S : Shape) (K : ℕ) (M : Mat) (G p q : ℤ → ℤ) (I : ℤ → Steps (ℤ × ℤ)) : Prop where
  ends : SitEnds S M G p q
  read : ∀ z, S.Row z → (I z).val = (p z, q z) ∧ (I z).cost ≤ K

theorem gapAt_spec (F : Fr B n κ S) (V : Sees S κ K M G m g) {z x : ℤ} (h : S.Feas z x) :
    (gapAt m g z x).val = G x - M z x ∧ (gapAt m g z x).cost ≤ K + κ := by
  have h1 := V.top x (F.good.first h)
  have h2 := V.mat z x h
  simp only [gapAt, val_bind, val_pure, cost_bind, cost_pure, h1.1, h2.1, true_and]; omega

theorem span_spec (F : Fr B n κ S) (hM : Rising S M) (hG : Top S b M G) (V : Sees S κ K M G m g) (hI : SitEnds S M G p q) {z w : ℤ}
    (hz : S.Row z) (hw : Sits S M G z w) : (span B m g z w).val = (p z, q z) ∧ (span B m g z w).cost ≤ κ + (K + κ) + two n (K + κ) := by
  have feas : ∀ x, S.adm z ≤ x → x ≤ B.x1 → S.Feas z x := fun x h1 h2 => F.feas.2 ⟨hz, h1, h2⟩
  have fw := F.feas.1 hw.1
  obtain ⟨a1, a2⟩ := F.adm z hz
  obtain ⟨h1, h2⟩ := gapAt_spec F V hw.1
  have test : ∀ x, S.adm z ≤ x → x ≤ B.x1 → ((do let v ← gapAt m g z x; return decide (v = (gapAt m g z w).val) : Steps Bool).val = true ↔ Sits S M G z x) := fun x x1 x2 => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (gapAt_spec F V (feas x x1 x2)).1, h1]
    refine ⟨fun h => ⟨feas x x1 x2, fun y hy => h.le.trans (hw.2 y hy)⟩, fun h => le_antisymm (h.2 w hw.1) (hw.2 x h.1)⟩
  have conv : ∀ i j k, S.adm z ≤ i → i ≤ j → j ≤ k → k ≤ B.x1 → ((do let v ← gapAt m g z i; return decide (v = (gapAt m g z w).val) : Steps Bool).val = true) →
      ((do let v ← gapAt m g z k; return decide (v = (gapAt m g z w).val) : Steps Bool).val = true) →
      ((do let v ← gapAt m g z j; return decide (v = (gapAt m g z w).val) : Steps Bool).val = true) := fun i j k h1 h2 h3 h4 h5 h6 =>
    (test j (by omega) (by omega)).2 (sits_convex F.good hM hG ((test i h1 (by omega)).1 h5) ((test k (by omega) h4).1 h6) h2 h3)
  have key := fun x h1 h2 => around_spec fw.2.1 fw.2.2 ((test w fw.2.1 fw.2.2).2 hw) conv (i := x) h1 h2
  have rng1 := (DynLIS.CubeBlock.K3.first_range (fun x => do let v ← gapAt m g z x; return decide (v = (gapAt m g z w).val)) (show S.adm z ≤ w + 1 by omega))
  have rng2 := (DynLIS.CubeBlock.K3.last_range (fun x => do let v ← gapAt m g z x; return decide (v = (gapAt m g z w).val)) (show w ≤ B.x1 + 1 by omega))
  have cst := around_cost (n := n) (κ := K + κ) (p := fun x => do let v ← gapAt m g z x; return decide (v = (gapAt m g z w).val))
    (show B.x1 - S.adm z ≤ n by have := F.from_x0 hz; have := F.args; omega) fw.2.1 fw.2.2 fun i h1 h2 => by
      simpa only [cost_bind, cost_pure, Nat.add_zero] using (gapAt_spec F V (feas i h1 h2)).2
  simp only [span, val_bind, val_pure, cost_bind, cost_pure, a1]
  have r1 : S.adm z ≤ (around (S.adm z) B.x1 w fun x => do let v ← gapAt m g z x; return decide (v = (gapAt m g z w).val)).val.1 := rng1.1
  have r2 : (around (S.adm z) B.x1 w fun x => do let v ← gapAt m g z x; return decide (v = (gapAt m g z w).val)).val.2 ≤ B.x1 := rng2.2
  revert key cst r1 r2
  generalize (around (S.adm z) B.x1 w fun x => do let v ← gapAt m g z x; return decide (v = (gapAt m g z w).val)) = r
  intro key cst r1 r2
  have kw := (key w fw.2.1 fw.2.2).1 ((test w fw.2.1 fw.2.2).2 hw)
  have iff' : ∀ x, S.adm z ≤ x → x ≤ B.x1 → (p z ≤ x ∧ x < q z ↔ r.val.1 ≤ x ∧ x ≤ r.val.2) := fun x h1 h2 => by rw [← key x h1 h2, test x h1 h2, hI z hz x]
  have hw' := (hI z hz w).1 hw
  have hp := F.feas.1 ((hI z hz (p z)).2 ⟨le_rfl, by omega⟩).1
  have hq := F.feas.1 ((hI z hz (q z - 1)).2 ⟨by omega, by omega⟩).1
  have e1 := (iff' (p z) hp.2.1 hp.2.2).1 ⟨le_rfl, by omega⟩
  have e2 := (iff' (q z - 1) hq.2.1 hq.2.2).1 ⟨by omega, by omega⟩
  have e3 := (iff' r.val.1 r1 (by omega)).2 ⟨le_rfl, by omega⟩
  have e4 := (iff' r.val.2 (by omega) r2).2 ⟨by omega, le_rfl⟩
  refine ⟨Prod.ext ?_ ?_, by unfold two; omega⟩ <;> simp only <;> omega

/-- The rows with a minimizer at `x`. -/
theorem tied_spec (F : Fr B n κ S) (hM : Rising S M) (H : Rows S K M G p q I) (x : ℤ) :
    (∀ z, S.Row z → (Sits S M G z x ↔ (tied B I x).val.1 ≤ z ∧ z ≤ (tied B I x).val.2)) ∧ (B.lo ≤ (tied B I x).val.1 ∧ (tied B I x).val.2 ≤ B.hi) ∧
      (tied B I x).cost ≤ two n K := by
  obtain ⟨up, uq⟩ := ends_up F.good hM H.ends
  have rd := fun z h1 h2 => H.read z (F.row.2 ⟨h1, h2⟩)
  have u1 : DynLIS.CubeBlock.K3.Up B.lo B.hi fun z => do let i ← I z; return decide (x < i.2) := fun i j h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (rd i h1 (h2.trans h3)).1, (rd j (h1.trans h2) h3).1] at h ⊢
    exact h.trans_le (uq i j (F.row.2 ⟨h1, h2.trans h3⟩) (F.row.2 ⟨h1.trans h2, h3⟩) h2)
  have u2 : Down B.lo B.hi fun z => do let i ← I z; return decide (i.1 ≤ x) := fun i j h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (rd i h1 (h2.trans h3)).1, (rd j (h1.trans h2) h3).1] at h ⊢
    exact (up i j (F.row.2 ⟨h1, h2.trans h3⟩) (F.row.2 ⟨h1.trans h2, h3⟩) h2).trans h
  have hs := F.some
  refine ⟨fun z hz => ?_, ⟨(DynLIS.CubeBlock.K3.first_range _ (by omega)).1, (DynLIS.CubeBlock.K3.last_range _ (by omega)).2⟩, both_cost F.rows fun i h1 h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := F.row.1 hz
    refine Iff.trans ?_ (both_spec u1 u2 h1 h2)
    simp only [val_bind, val_pure, decide_eq_true_eq, (rd z h1 h2).1, H.ends z hz x]; exact and_comm
  · have := (rd i h1 h2).2
    simp only [cost_bind, cost_pure]; omega

/-! ### One version -/

/-- What is known of a version whose readers cost `K`. -/
structure At (B : Base) (S : Shape) (κ K : ℕ) (R : Roots) (M : Mat) (b G g u p q : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ) : Prop where
  rising : Rising S M
  top : Top S b M G
  sees : Sees S κ K M G m (R.G.get B.G)
  wit : ∀ z, S.Row z → (R.u.get B.u z).val = u z ∧ (R.u.get B.u z).cost ≤ K
  sit : ∀ z, S.Row z → Sits S M G z (u z)
  up : Up S u
  gap : ∀ z x, Sits S M G z x → g z = G x - M z x - b z
  zero : ∀ l h, B.lo ≤ l → h ≤ B.hi → (IsFirst g l h 0 (R.z.firstLe B.z l h 0).val ∧ (R.z.firstLe B.z l h 0).cost ≤ K) ∧
    IsLast g l h 0 (R.z.lastLe B.z l h 0).val ∧ (R.z.lastLe B.z l h 0).cost ≤ K
  ends : SitEnds S M G p q

variable {R : Roots} {u gp : ℤ → ℤ}

namespace At

theorem gap_nonneg (H : At B S κ K R M b G gp u p q m) {z : ℤ} (hz : S.Row z) : 0 ≤ gp z := by
  have h := H.sit z hz
  have := weight_le H.top h.1
  rw [H.gap z _ h]; omega

/-- A row with a minimizer at `x` wins there exactly if its gap is zero. -/
theorem wins (H : At B S κ K R M b G gp u p q m) {z x : ℤ} : Wins S b M G z x ↔ Sits S M G z x ∧ gp z = 0 := by
  rw [wins_iff H.top]
  refine and_congr_right fun h => ?_
  rw [H.gap z x h]; omega

theorem rows (F : Fr B n κ S) (H : At B S κ K R M b G gp u p q m) : Rows S (K + (κ + (K + κ) + two n (K + κ))) M G p q (Dual.ends B m R) :=
  ⟨H.ends, fun z hz => by
    obtain ⟨h1, h2⟩ := H.wit z hz
    obtain ⟨h3, h4⟩ := span_spec F H.rising H.top H.sees H.ends hz (H.sit z hz)
    simp only [Dual.ends, val_bind, cost_bind, h1]
    exact ⟨h3, by omega⟩⟩

end At

/-- The cost of the ends of a row in the version. -/
def rowC (n κ K : ℕ) : ℕ := K + (κ + (K + κ) + two n (K + κ))

/-- **The maximum at `x`, and the first and last row that attain it.** -/
theorem ask_spec (F : Fr B n κ S) (H : At B S κ K R M b G gp u p q m) {x : ℤ} (hx : S.Col x) :
    (ask B m R x).val.1 = G x ∧ IsLeast {z | Wins S b M G z x} (ask B m R x).val.2.1 ∧ IsGreatest {z | Wins S b M G z x} (ask B m R x).val.2.2 ∧
      (ask B m R x).cost ≤ 3 * K + two n (rowC n κ K) := by
  obtain ⟨t1, ⟨t2, t3⟩, t4⟩ := tied_spec F H.rising (H.rows F) x
  obtain ⟨g1, g2⟩ := H.sees.top x hx
  obtain ⟨⟨f1, f2⟩, l1, l2⟩ := H.zero _ _ t2 t3
  obtain ⟨w, fw, hw⟩ := H.top.hit x hx
  have ww := (H.wins (z := w)).1 ⟨fw, hw⟩
  have rw' := (t1 w fw.1).1 ww.1
  have nn : ∀ i, (tied B (ends B m R) x).val.1 ≤ i → i ≤ (tied B (ends B m R) x).val.2 → 0 ≤ gp i := fun i h1 h2 => H.gap_nonneg (F.row.2 ⟨by omega, by omega⟩)
  have win : ∀ z, Wins S b M G z x ↔ ((tied B (ends B m R) x).val.1 ≤ z ∧ z ≤ (tied B (ends B m R) x).val.2) ∧ gp z = 0 := fun z => by
    rw [H.wins]
    refine and_congr_left fun _ => ⟨fun h => (t1 z h.1.1).1 h, fun h => (t1 z (F.row.2 ⟨by omega, by omega⟩)).2 h⟩
  simp only [ask, val_bind, val_pure, cost_bind, cost_pure]
  refine ⟨g1, ?_, ?_, ?_⟩
  · obtain ⟨a, c⟩ := f1.zero nn
    rcases e : (R.z.firstLe B.z (tied B (ends B m R) x).val.1 (tied B (ends B m R) x).val.2 0).val with _ | i
    · exact absurd ww.2 (c.1 e w rw'.1 rw'.2)
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := a i (by rw [e]; rfl)
      refine ⟨(win i).2 ⟨⟨a1, a2⟩, a3⟩, fun j hj => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (win j).1 hj
      by_contra h
      exact a4 j h1 (not_le.1 h) h3
  · obtain ⟨a, c⟩ := l1.zero nn
    rcases e : (R.z.lastLe B.z (tied B (ends B m R) x).val.1 (tied B (ends B m R) x).val.2 0).val with _ | i
    · exact absurd ww.2 (c.1 e w rw'.1 rw'.2)
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := a i (by rw [e]; rfl)
      refine ⟨(win i).2 ⟨⟨a1, a2⟩, a3⟩, fun j hj => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (win j).1 hj
      by_contra h
      exact a4 j (not_le.1 h) h2 h3
  · have t5 : (tied B (ends B m R) x).cost ≤ two n (rowC n κ K) := t4
    omega

end RangeLIS.BelowHalf.Dual
