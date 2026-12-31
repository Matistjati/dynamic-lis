import RangeLIS.Short.CellsPart

/-!
# Short proof: the time for the rectangles

**Paper:** lem:cells, "in time `≲ 1 + m`"; sec:layers, the layers of `≲ 1` rectangles, each in time `≲ 1 + m`.

`cells_time`: the cost of `cells`; **`cells_ok : CellsOk cells`**.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Sample (bins)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L six_le lg_le_L one_le_pow pow_mono const_le)
open DynLIS.CubeOuter
open DynLIS.CubeOuter.O2 (byKey)

variable {W : Truth} {r : Life} {E : Env}

theorem mapsT_cost {α β : Type} {f : α → Steps β} {c : ℕ} : ∀ {l : List α}, (∀ x ∈ l, (f x).cost ≤ c) → (stepsT f l).cost ≤ l.length * c + 1
  | [], _ => by simp [stepsT]
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := mapsT_cost (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [stepsT, cost_bind, cost_pure, List.length_cons]
    have : (l.length + 1) * c = l.length * c + c := by ring
    omega

theorem rowsT_cost (X₁ : ℤ) {ps : List PaperText.Below.Pt} {N : ℕ} (h : ps.length ≤ N) : (rowsT X₁ ps).cost ≤ 4 * lg N * ps.length + 4 * ps.length + 5 := by
  have m := DynLIS.CubeOuter.O2.msort_steps byKey ps.length ps h
  have pm : (msort byKey ps.length ps).1.Perm ps := msort_perm byKey _ _
  have l1 := pm.length_eq
  have e : (rowsT X₁ ps).cost = (ps.length + 1) + ((msort byKey ps.length ps).2 + (((msort byKey ps.length ps).1.length + 1) + ((((msort byKey ps.length ps).1.filter fun q => decide (q.2 ≤ X₁)).length + 1) +
      (((((msort byKey ps.length ps).1.filter fun q => decide (q.2 ≤ X₁)).map fun q => q.2 - 1).length + 1))))) := by simp [rowsT]
  rw [e, List.length_map]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add m (Nat.add_le_add (Nat.succ_le_succ l1.le) (Nat.add_le_add (Nat.succ_le_succ ((List.length_filter_le _ _).trans l1.le)) (Nat.succ_le_succ ((List.length_filter_le _ _).trans l1.le))))) _) ?_
  omega

theorem cellOfT_cost (M : ℕ) (χs : List ℕ) {Z : List PaperText.Below.Pt} {N : ℕ} (h : Z.length ≤ N) (t : BelowHalf.Term) : (cellOfT M χs Z t).cost ≤ (44 * lg N + 5 * χs.length + 12) * (Z.length + 1) := by
  have hp := List.length_filter_le (fun q : PaperText.Below.Pt => decide (t.l < q.2 ∧ q.2 ≤ t.w)) Z
  have e1 := rowsT_cost t.h (hp.trans h)
  have e2 := BelowHalf.layersS_cost (B := M) (hp.trans h) χs
  have e3 : (cellOfT M χs Z t).cost ≤ (Z.length + 1) + ((Z.length + 1) + ((rowsT t.h (Z.filter fun q => decide (t.l < q.2 ∧ q.2 ≤ t.w))).cost + (BelowHalf.layersS M χs (Z.filter fun q => decide (t.l < q.2 ∧ q.2 ≤ t.w))).cost)) := by
    unfold cellOfT
    by_cases k : t.kind.isHigh <;> simp only [k, cost_bind, val_bind, cost_filterL, val_filterL, cost_lenL, val_lenL, cost_ite, cost_pure, if_true, Bool.false_eq_true, if_false]
    · exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.succ_le_succ hp) (Nat.add_le_add le_rfl le_rfl))
    · exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.succ_le_succ hp) (Nat.le_add_right _ _))
  generalize (Z.filter fun q => decide (t.l < q.2 ∧ q.2 ≤ t.w)) = ps at hp e1 e2 e3
  refine e3.trans ?_
  have e4 : 4 * lg N * ps.length ≤ 4 * lg N * Z.length := Nat.mul_le_mul_left _ hp
  have e5 : (40 * lg N + 5 * χs.length) * (ps.length + 1) ≤ (40 * lg N + 5 * χs.length) * (Z.length + 1) := Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ (Z.length + 1) + ((Z.length + 1) + ((4 * lg N * Z.length + 4 * Z.length + 5) + (40 * lg N + 5 * χs.length) * (Z.length + 1))) := by omega
    _ ≤ (Z.length + 1) + ((Z.length + 1) + ((4 * lg N * (Z.length + 1) + 5 * (Z.length + 1)) + (40 * lg N + 5 * χs.length) * (Z.length + 1))) := by
        have : 4 * lg N * Z.length ≤ 4 * lg N * (Z.length + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        omega
    _ = (44 * lg N + 5 * χs.length + 7) * (Z.length + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- **The rectangles are found in time `≲ 1 + m`.** -/
theorem cells_time (h : r.Ok W E) (hn : E.n = W.n) (U : Unit r W) (lo : r.G.I.d < r.G.mid) (hi : r.G.mid ≤ r.G.I.e) : (cells r.G).cost ≤ L W.n ^ cellA E.b * (1 + r.G.Z.length) := by
  obtain ⟨-, len, ct⟩ := cross_part h U lo hi
  have zn : r.G.Z.length ≤ W.n := by
    have h4 := Clock.pts_few (J := r.G.I) (D := r.G.I.D₀) h.truth h.right.place.labels.2.1
    have h5 := h.right.place.labels
    rw [← h.right.list] at h4; omega
  have hp := per_le zn
  obtain ⟨d1, d2⟩ := draws_le E.b W.n
  have h6 := six_le W.n
  have hl : lg r.G.Z.length ≤ L W.n := (DynLIS.CubeBlock.K3.lg_mono zn).trans (lg_le_L _)
  have cl : (chis W).length = Curve.Sample.draws E.b W.n := by unfold chis; rw [List.length_ofFn, h.truth.layers]
  set q := 16 * (3 * E.b + 20) + 5 with hq
  set m := r.G.Z.length with hm
  clear_value q
  -- one rectangle
  have one : 44 * lg m + 5 * (chis W).length + 12 ≤ L W.n ^ (q + 2) := by
    rw [cl]
    have a1 : L W.n ^ (q + 1) = L W.n ^ q * L W.n := pow_succ _ _
    have a2 : L W.n ^ (q + 2) = L W.n ^ (q + 1) * L W.n := pow_succ _ _
    have a3 : L W.n ^ 4 ≤ L W.n ^ (q + 1) := pow_mono _ (by omega)
    have a4 : L W.n ^ 4 = L W.n * L W.n * L W.n * L W.n := by ring
    have a5 : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
    have a6 : L W.n ^ q * 6 ≤ L W.n ^ q * L W.n := Nat.mul_le_mul_left _ h6
    have a7 : L W.n ^ (q + 1) * 6 ≤ L W.n ^ (q + 1) * L W.n := Nat.mul_le_mul_left _ h6
    have a8 : 36 * L W.n * 6 ≤ L W.n * L W.n * L W.n * L W.n := Nat.mul_le_mul a5 h6
    omega
  have cost : (cells r.G).cost ≤ (Curve.Sample.draws E.b W.n + 1) + ((m + 1) + ((m + 1) + ((cellTs W r).cost + ((cellTs W r).val.length * ((44 * lg m + 5 * (chis W).length + 12) * (m + 1)) + 1)))) := by
    have e : (cells r.G).cost = ((chis W).length + 1) + ((m + 1) + ((m + 1) + ((cellTs W r).cost + (stepsT (cellOfT (bins W.n) (chis W) (ptsOf W r.G.I r.G.I.D₀)) (cellTs W r).val).cost))) := by
      unfold cells cellsWith cellTs
      simp only [cost_bind, cost_mapL, cost_filterL, val_bind, val_mapL, val_filterL, List.map_id]
      rw [h.right.seed, seed_chis, hm, h.right.list]
      rfl
    rw [e, cl]
    have := mapsT_cost (f := cellOfT (bins W.n) (chis W) (ptsOf W r.G.I r.G.I.D₀)) (l := (cellTs W r).val) fun t _ => cellOfT_cost (bins W.n) (chis W) (N := m) (Z := ptsOf W r.G.I r.G.I.D₀) (by rw [hm, h.right.list]) t
    rw [← h.right.list, ← hm] at this
    rw [← h.right.list]
    rw [cl] at this
    omega
  refine cost.trans ?_
  have big : (cellTs W r).val.length * ((44 * lg m + 5 * (chis W).length + 12) * (m + 1)) ≤ L W.n ^ (q + 27) * (m + 1) := by
    calc _ ≤ L W.n ^ 25 * (L W.n ^ (q + 2) * (m + 1)) := Nat.mul_le_mul (len.trans hp) (Nat.mul_le_mul_right _ one)
      _ = _ := by rw [← mul_assoc, ← pow_add, show 25 + (q + 2) = q + 27 from by ring]
  have ct' : (cellTs W r).cost ≤ 4 * L W.n ^ (q + 27) * (m + 1) := by
    have a3 : L W.n ^ 4 ≤ L W.n ^ (q + 27) := pow_mono _ (by omega)
    have a4 : L W.n ^ 25 ≤ L W.n ^ (q + 27) := pow_mono _ (by omega)
    have a5 : 27 * L W.n ≤ L W.n ^ 4 := by
      have : L W.n ^ 4 = L W.n * L W.n * L W.n * L W.n := by ring
      have : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
      nlinarith
    calc _ ≤ _ := ct
      _ ≤ 27 * L W.n * (2 * m + 2) + 2 * L W.n ^ 25 := by gcongr
      _ ≤ L W.n ^ (q + 27) * (2 * m + 2) + 2 * L W.n ^ (q + 27) := by gcongr; exact a5.trans a3
      _ ≤ L W.n ^ (q + 27) * (2 * m + 2) + 2 * L W.n ^ (q + 27) * (m + 1) := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = _ := by ring
  have dr : Curve.Sample.draws E.b W.n ≤ L W.n ^ (q + 27) * (m + 1) := (d2.trans (pow_mono _ (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have un : m + 1 ≤ L W.n ^ (q + 27) * (m + 1) := Nat.le_mul_of_pos_left _ (one_le_pow _ _)
  calc _ ≤ 10 * (L W.n ^ (q + 27) * (m + 1)) := by
        have : 4 * L W.n ^ (q + 27) * (m + 1) = 4 * (L W.n ^ (q + 27) * (m + 1)) := by ring
        omega
    _ ≤ L W.n ^ 2 * (L W.n ^ (q + 27) * (m + 1)) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = L W.n ^ (q + 29) * (1 + m) := by rw [← mul_assoc, ← pow_add, Nat.add_comm m 1, show 2 + (q + 27) = q + 29 from by ring]
    _ ≤ _ := Nat.mul_le_mul_right _ (pow_mono _ (by unfold cellA; omega))

/-- **lem:cells, eq:pivots, eq:quota, lem:dense: the contract of the program for the rectangles.** -/
theorem cells_ok : CellsOk cells := fun b => ⟨cellA b, fun H W r h hn hr => by
  obtain ⟨-, ⟨lo, hi⟩, hx, hq⟩ := hr
  have U := unit_of h hx hq
  obtain ⟨c1, c2, c3, c4, c5⟩ := cells_right h rfl U lo hi
  have le : L W.n ^ 25 ≤ L W.n ^ cellA b := pow_mono _ (by unfold cellA; omega)
  have c6 := cells_time h rfl U lo hi
  have c7 := c5.trans (Nat.mul_le_mul_right _ le)
  exact ⟨c1, c2, c3.trans le, c4, c7, c6⟩⟩

end RangeLIS.Short
