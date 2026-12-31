import RangeLIS.Curve.OLayerGood

/-!
# O3, step 1: the second product as the old optimizer of H (`TwoReads`)

**Paper:** `lem:opening`.

"All old restricted first and unrestricted second queries then cost `≲ 1`": at every settled version, with both ties, and with private unit shifts of the pivots (H changes the weights of the pivots of the new product against the old one).
A shift of `v … v'` cuts the order of the pivots at two places at most, so the second tree is repaired at two seams.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Vec vecGood)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {T : Layered} {A C : Mat} {h : ℤ → ℤ} {n κ : ℕ} {W : ℤ}

/-- The version `s` has the weights `b` of the pivots: the first maxima of a settled name and private shifts. -/
def TwoIs (T : Layered) (A C : Mat) (s : Layered.Two) (b : ℤ → ℤ) : Prop := ∃ w e, OneIs T.a T.slab A s.ver.one w ∧ Vec.Is False (fun _ => 0) T.p₀ T.p₁ s.v e ∧
  (∀ p, T.p₀ ≤ p → p ≤ T.p₁ → b p = T.first A w p + e p) ∧ T.SecondIs C s.ver.two b

/-- The seams of a shift. -/
theorem seams_spec (T : Layered) (v v' : ℤ) (c : ℤ) {p : ℤ} (h1 : T.p₀ ≤ p) (h2 : p < T.p₁) (h : (if v ≤ p + 1 ∧ p + 1 ≤ v' then c else 0) ≠ if v ≤ p ∧ p ≤ v' then c else 0) : (p - T.p₀).toNat ∈ T.seams v v' := by
  unfold Layered.seams
  rw [List.mem_append]
  by_cases a : v ≤ p + 1 ∧ p + 1 ≤ v'
  · have b : ¬ (v ≤ p ∧ p ≤ v') := fun b => h (by rw [ite_eq_left a, ite_eq_left b])
    have e : v = p + 1 := by omega
    left; rw [ite_eq_left (by omega), List.mem_singleton]; omega
  · by_cases b : v ≤ p ∧ p ≤ v'
    · have e : v' = p := by omega
      right; rw [ite_eq_left (by omega), List.mem_singleton]; omega
    · exact absurd (by rw [ite_eq_right a, ite_eq_right b]) h

theorem seams_length (T : Layered) (v v' : ℤ) : (T.seams v v').length ≤ 2 := by
  unfold Layered.seams; rw [List.length_append]; split_ifs <;> simp

/-- The wins of a column are the best pivots. -/
theorem wins_iff {b G : ℤ → ℤ} (hG : Top T.right b C G) {j : ℤ} (h1 : T.z₀ ≤ j) (h2 : j ≤ T.z₁) (p : ℤ) : Wins T.right b C G p j ↔ High.Best T.p₀ T.p₁ (fun p => b p + C p j) p := by
  have fe : ∀ {q}, T.right.Feas q j ↔ T.p₀ ≤ q ∧ q ≤ T.p₁ := fun {q} => feas_full.trans ⟨fun f => f.1, fun f => ⟨f, h1, h2⟩⟩
  have le := hG.le
  constructor
  · rintro ⟨f, e⟩
    refine ⟨fe.1 f, fun q q1 q2 => ?_⟩
    have := le q j (fe.2 ⟨q1, q2⟩)
    beta_reduce; omega
  · rintro ⟨f, m⟩
    refine ⟨fe.2 f, le_antisymm (le p j (fe.2 f)) ?_⟩
    obtain ⟨q, q1, q2⟩ := hG.hit j (col_full.2 ⟨h1, h2⟩)
    have := m q (fe.1 q1).1 (fe.1 q1).2
    beta_reduce at this; omega

/-- **The second product as the old optimizer of H.** -/
noncomputable def twoReads : {P // TwoReads P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => 6 * (2 * lg n + 3 + (oneReads.1.unit n κ + vecGood.1.unit n 0 + κ)) + vecGood.1.unit n 0 +
      2 * (44 * ((2 * lg n + 3) * (2 * lg n + 3) * (2 * lg n + 3 + (oneReads.1.unit n κ + vecGood.1.unit n 0 + κ)))) + 1 := by cheap
  refine ⟨P, fun n κ T A C h W f => ⟨TwoIs T A C, ⟨fun s b G k hG j hj => ?_, fun s b k up v v' => ?_⟩, fun s w k => ?_⟩⟩
  all_goals
    have hn := hP n κ
    beta_reduce at hn
    have hp : T.p₀ ≤ T.p₁ := f.slab.pivots.1
    have hpn : T.p₁ - T.p₀ ≤ n := f.slab.pivots.2
    have V := vecGood.2 n 0 T.p₀ T.p₁ zeroCold _ hp hpn zero_reads
  · obtain ⟨w, e, k1, k2, k3, t, k4, k5⟩ := k
    obtain ⟨j1, j2⟩ := col_full.1 hj
    have rd := (V.2 False s.v e (fun h => h.elim) k2).1
    obtain ⟨a1, a2, a3⟩ := second_ask f k1 rd k3 k5 j1 j2
    have wi := wins_iff hG j1 j2
    have st : {p | Wins T.right b C G p j} = {p | High.Best T.p₀ T.p₁ (fun p => b p + C p j) p} := Set.ext wi
    have ev : (T.twoSolver.ask s j).val = ((RangeLIS.PaperText.Switch.ask (T.entryT s.ver.one (s.v.get zeroCold)) true t 0 (T.marks - 1) (j - T.z₀).toNat).val.1,
        T.p₀ + (RangeLIS.PaperText.Switch.ask (T.entryT s.ver.one (s.v.get zeroCold)) true t 0 (T.marks - 1) (j - T.z₀).toNat).val.2,
        T.p₀ + (RangeLIS.PaperText.Switch.ask (T.entryT s.ver.one (s.v.get zeroCold)) false t 0 (T.marks - 1) (j - T.z₀).toNat).val.2) := by
      simp only [Layered.twoSolver, k4, Option.getD_some, val_bind, val_pure]
    have ec : (T.twoSolver.ask s j).cost = (RangeLIS.PaperText.Switch.ask (T.entryT s.ver.one (s.v.get zeroCold)) true t 0 (T.marks - 1) (j - T.z₀).toNat).cost +
        ((RangeLIS.PaperText.Switch.ask (T.entryT s.ver.one (s.v.get zeroCold)) false t 0 (T.marks - 1) (j - T.z₀).toNat).cost + 0) := by
      simp only [Layered.twoSolver, k4, Option.getD_some, cost_bind, cost_pure]
    intro r
    rw [show r.val = _ from ev, show r.cost = _ from ec, st]
    refine ⟨?_, a1, a2, ?_⟩
    · rw [(a3 true).1, ← High.Best.eq a1.1]
      exact ((wi _).2 a1.1).2
    · have b1 := (a3 true).2
      have b2 := (a3 false).2
      beta_reduce at b1 b2
      omega
  · obtain ⟨w, e, k1, k2, k3, t, k4, k5⟩ := k
    have rd := (V.2 False s.v e (fun h => h.elim) k2).1
    obtain ⟨u1, u2⟩ := (V.2 False s.v e (fun h => h.elim) k2).2.1 v v' (if up then 1 else -1)
    have es : (if up then (1 : ℤ) else -1) = Dual.sign up := by cases up <;> rfl
    set c : ℤ := (if up then 1 else -1) with hc
    set N := s.v.add zeroCold v v' c with eN
    have rd' := (V.2 False N.val _ (fun h => h.elim) u1).1
    set b' : ℤ → ℤ := fun p => if v ≤ p ∧ p ≤ v' then b p + Dual.sign up else b p with hb'
    have k3' : ∀ p, T.p₀ ≤ p → p ≤ T.p₁ → b' p = T.first A w p + (if v ≤ p ∧ p ≤ v' then e p + c else e p) := fun p p1 p2 => by
      rw [hb']; beta_reduce; rw [← es, k3 p p1 p2]; split_ifs <;> ring
    obtain ⟨r1, r2⟩ := second_repair f k1 k1 rd rd' k3 k3' k5 (T.seams v v') fun p p1 p2 hne => seams_spec T v v' c p1 p2 fun h => hne (by
      rw [k3' p p1 p2.le, k3' (p + 1) (by omega) (by omega), k3 p p1 p2.le, k3 (p + 1) (by omega) (by omega)]
      split_ifs at h ⊢ <;> omega)
    set R := RangeLIS.PaperText.Switch.repair (fun _ => 0) T.ends (T.entryT s.ver.one (N.val.get zeroCold)) t 0 (T.marks - 1) (T.seams v v') with eR
    have ev : (T.twoSolver.shift s up v v').val = ⟨⟨s.ver.one, some R.val⟩, N.val⟩ := by
      simp only [Layered.twoSolver, k4, Option.getD_some, val_bind, val_pure]; rfl
    have ec : (T.twoSolver.shift s up v v').cost = N.cost + (R.cost + 0) := by
      simp only [Layered.twoSolver, k4, Option.getD_some, cost_bind, cost_pure]
      try rfl
    intro r
    rw [show r.val = _ from ev, show r.cost = _ from ec]
    refine ⟨⟨w, _, k1, u1, k3', _, rfl, r1⟩, ?_⟩
    have b1 := r2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (seams_length T v v')) 1)
    rw [pow_two] at b1
    omega
  · obtain ⟨v1, v2⟩ := V.1
    refine ⟨⟨w, fun _ => 0, k.one, v1 False, fun p _ _ => (add_zero _).symm, k.two⟩, ?_⟩
    show (Vec.start T.p₀ T.p₁).cost + 0 ≤ _
    omega

end RangeLIS.Curve.Low
