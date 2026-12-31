module

public import RangeLIS.Corridor.CostArith
public import RangeLIS.Corridor.ValBisectCost
public import RangeLIS.Corridor.ValFacts

/-!
# The steps of `paths` (`BisectCostStmt`)

`paths_cost_len` is `V3.paths_cost` with one thing more for the caller: the lists of midpoints are not longer than the list of asks, so
the bound for `sweep` is needed only for batches that fit. All depths together have one midpoint for every ask, so the part of
`LvlCost.sweep` that grows with `m` is paid once (`12 q`), and the part for the edits at each of the at most `D` depths.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W4

variable {C : Type} {n : ℕ} {b : Block C} {v : View} {rev : Bool} {asks : List Ask} {S : Block C → View → Prop} {V : Lvl C} {c e : ℕ}

/-- `fuel` depths from a legal state. -/
theorem pathGo_cost_len (F : V3.Facts n v rev) (hV : SweepGood n S V.sweep) (hb : S b v) (h1 : ∀ a ∈ asks, AskOK n b rev a)
    (h2 : asks.Pairwise Ask.Le) (hc : ∀ ms, ms ≠ [] → ms.length ≤ asks.length → V3.Legal n b v rev ms →
      (V.sweep b rev ms).cost ≤ c * ms.length + e) :
    ∀ (fuel : ℕ) (L : List (ℕ × ℕ)) (res : Array Path) (solved : ℕ → Prop), V3.Inv n v rev asks solved L res →
      V3.total L ≤ asks.length →
      (pathGo V b rev asks.toArray fuel L res).cost ≤ (c + 4) * V3.total L + (e + 4) * fuel + 1
  | 0, L, res, solved, _, _ => by simp [pathGo]
  | fuel + 1, L, res, solved, I, hT => by
    by_cases hL : L = []
    · subst hL
      simp [pathGo]
    · have h3 := I.legal F h1 h2
      have hs := fun s hs => (I.gap.1 s hs).1
      have h7 := V3.total_next L hs
      have h4 := pathGo_cost_len F hV hb h1 h2 hc fuel _ _ _ (I.next (hV b v hb rev _ h3.1 h3.2)) (by omega)
      have h5 := hc _ (by simpa using hL) (by simpa using (V3.length_le_total L hs).trans hT) h3
      have h6 := V3.writeMids_cost L (V.sweep b rev (L.map (midOf asks.toArray res))).val res
      have h8 : (c + 4) * V3.total (L.flatMap spanNext) + (c + 4) * L.length = (c + 4) * V3.total L := by rw [← Nat.mul_add, h7]
      rw [List.length_map] at h5
      simp only [pathGo, List.isEmpty_iff, hL, cost_bind, cost_tick, cost_mapL, val_mapL, V3.nextSpans_cost,
        V3.nextSpans_val, ite_false]
      rw [Nat.add_mul c 4 L.length] at h8
      rw [Nat.mul_succ]
      omega

/-- The steps of `paths` from a bound for one depth that is linear in the number of midpoints, for batches no longer than the asks. -/
theorem paths_cost_len (hV : LvlGood n S V) (hb : S b v) (h1 : ∀ a ∈ asks, AskOK n b rev a) (h2 : asks.Pairwise Ask.Le)
    (hc : ∀ ms, ms ≠ [] → ms.length ≤ asks.length → V3.Legal n b v rev ms → (V.sweep b rev ms).cost ≤ c * ms.length + e) :
    (paths V b rev asks).cost ≤ (c + 8) * asks.length + (e + 5) * (Nat.log 2 asks.length + 1) + 6 := by
  rcases Nat.eq_zero_or_pos asks.length with h | hN
  · rw [List.length_eq_zero_iff.mp h]
    simp [paths]
  have hne : asks ≠ [] := List.ne_nil_of_length_pos hN
  have ht : V3.total [(0, asks.length - 1)] = asks.length := by simp [V3.total]; omega
  have key := pathGo_cost_len (V3.facts_of factsStmt (hV.frame b v hb) rev) hV.sweep hb h1 h2 hc (Nat.log 2 asks.length + 1) _ _ _
    (V3.Inv.start (n := n) (v := v) (rev := rev) (res := (List.replicate asks.length (default : Path)).toArray) hN (by simp)) ht.le
  rw [ht] at key
  simp only [paths, List.isEmpty_iff, hne, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, cost_replicateL,
    val_replicateL, List.size_toArray, List.length_replicate, (SqrtAlg.log2S_spec _).1, (SqrtAlg.log2S_spec _).2, V3.cellsA_cost,
    ite_false]
  have e1 : (c + 8) * asks.length = (c + 4) * asks.length + 4 * asks.length := by ring
  have e2 : (e + 5) * (Nat.log 2 asks.length + 1) = (e + 4) * (Nat.log 2 asks.length + 1) + (Nat.log 2 asks.length + 1) := by ring
  rw [e1, e2]
  omega

/-- The unit is large. -/
theorem le_unitU {n D : ℕ} (hD : 12 ≤ D) : 1000 ≤ unitU n D := by
  have h1 := two_le_lg n
  have h2 : 144 ≤ D ^ 2 := by nlinarith
  have h3 : 4 ≤ lg n ^ 2 := by nlinarith
  have h4 : 1200 ≤ sig n := by unfold sig cF; omega
  unfold unitU
  calc 1000 ≤ 4 * 144 * 1200 := by norm_num
    _ ≤ 4 * D ^ 2 * sig n := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2) h4

/-- From the steps of all depths to the left side of `paths_arith`. -/
theorem collect {W U F D q d L : ℕ} (hU : 1000 ≤ U) (hL : L ≤ D) (hD : 12 ≤ D) (hd : 1 ≤ d) :
    (W * 12 + 8) * q + (W * (20 * d) + 2 * F * d + 5) * L + 6 ≤ W * (12 * q + 20 * D * d) + 2 * D * F * d + U * (q + D * d) := by
  have h1 : (W * (20 * d) + 2 * F * d + 5) * L ≤ (W * (20 * d) + 2 * F * d + 5) * D := Nat.mul_le_mul_left _ hL
  have h2 : D ≤ D * d := Nat.le_mul_of_pos_right D hd
  have h3 : 1000 * (q + D * d) ≤ U * (q + D * d) := Nat.mul_le_mul_right _ hU
  have e1 : (W * 12 + 8) * q + (W * (20 * d) + 2 * F * d + 5) * D = W * (12 * q + 20 * D * d) + 2 * D * F * d + 8 * q + 5 * D := by
    ring
  omega

end W4

/-- : the steps of bisection, from the steps of one depth. -/
theorem bisectCostStmt : BisectCostStmt := by
  intro C n K M D a F S V hp hV cV b v hb hd rev asks h1 h2 hN
  have hD := hp.D12
  have key := W4.paths_cost_len (c := unitU n D * K * 12) (e := unitU n D * K * (20 * v.d) + 2 * F * v.d) hV hb h1 h2
    fun ms h3 h4 h5 => by
      have := cV.sweep b v hb hd rev ms h5.1 h5.2 (List.length_pos_iff.mpr h3) (h4.trans hN)
      rw [Nat.mul_add, ← Nat.mul_assoc] at this
      omega
  have hL : Nat.log 2 asks.length + 1 ≤ D := by
    have h3 : Nat.log 2 asks.length ≤ Nat.log 2 (2 ^ (D - 2)) := Nat.log_mono_right hN
    rw [Nat.log_pow (by norm_num)] at h3
    omega
  exact key.trans ((W4.collect (W4.le_unitU hD) hL hD hd).trans (paths_arith (unitU n D) F D asks.length v.d hp.K1))

end RangeLIS.Corridor.Alg
