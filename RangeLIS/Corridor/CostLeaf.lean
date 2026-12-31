module

public import RangeLIS.Corridor.CostLeafBase
public import RangeLIS.Corridor.EditsRuns
public import RangeLIS.Corridor.ValJobRuns

/-!
# The steps at a leaf (2): the contract `LeafCostStmt`

* Undecided boxes: exactly those on which the difference is not constant (`V2.leafBox_none`), so at most two per edit (`nonconstStmt`).
* A batch of midpoints: the rows are disjoint, so all lists of runs together have at most `m + d` runs. A run costs one search in
  `monoRuns` and one `Job.best` in `choose`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W2

open Steps

variable {n K M D : ℕ} {b : Leaf} {v : View} {rev : Bool}

/-! ### Undecided boxes -/

theorem count_open (h : LeafIs n b v) (rev : Bool) {qs : List Box} (hg : ∀ q ∈ qs, q.Good) (ho : qs.Pairwise Box.Before) :
    (qs.countP fun q => (leafBox b rev q).val.isNone) ≤ 2 * v.d := by
  obtain ⟨d, hd, E⟩ := (factsStmt _ n b v h.1 rev).2.2.2.2.2.2.2
  rw [List.countP_eq_length_filter]
  refine (nonconstStmt transferStmt concatStmt d _ _ E _ (fun q hq => ?_) (ho.filter _)).trans (Nat.mul_le_mul_left 2 hd)
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
  exact ⟨hg q h1, V2.leafBox_none h rev q (hg q h1) (Option.isNone_iff_eq_none.1 h2)⟩

theorem leaf_screenCost (n N K M D : ℕ) (hp : ParOK n K M D) :
    ScreenCost n N (unitU n D) (aS 0) 0 (LeafF n M) leafScreen := by
  rintro b v ⟨h, _⟩ rev qs ⟨hq, ho, _⟩
  have hs := big_sig n
  have hU : 576 * sig n ≤ unitU n D := by
    have : 4 * 12 ^ 2 * sig n ≤ 4 * D ^ 2 * sig n := by have := hp.D12; gcongr
    simpa [unitU] using this
  constructor
  · have h1 := cost_traverseL_le (leafBox b rev) qs _ fun q _ => leafBox_cost h rev q
    have h2 : (2 * sig n + 3 + 1) * qs.length ≤ 576 * sig n * qs.length := Nat.mul_le_mul_right _ (by omega)
    have h3 := Nat.mul_le_mul_right (1 + qs.length) hU
    have h4 : 1 * qs.length ≤ 576 * sig n * qs.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add] at h3
    simp only [leafScreen, cost_bind, cost_tick, cost_ite, cost_mapL]
    split_ifs <;> omega
  · rw [undecided, V2.leafScreen_val]
    split_ifs
    · rw [List.countP_map, List.countP_eq_zero.2 (by simp)]
      exact Nat.zero_le _
    · rw [List.countP_map]
      exact count_open h rev (fun q hq' => (hq q hq').1) ho

/-! ### Certificates -/

theorem boxOf_good (h : LeafIs n b v) {p : List ℕ × List ℕ} (hp : PairOK n v p) : (boxOf p).Good := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [V2.leafIs_k h] at h1 h2 h3 h4
  rw [V2.boxOf_eq h1 h2]
  exact ⟨(h4 0 (by omega)).1, (h4 1 le_rfl).1, (h3 0 (by omega)).1, (h3 0 (by omega)).2⟩

theorem leafCerts_count (h : LeafIs n b v) (rev : Bool) {ps : List (List ℕ × List ℕ)} (hp : ∀ p ∈ ps, PairOK n v p)
    (ho : ps.Pairwise fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) :
    (leafCerts b rev ps).val.countP (fun c => !c) ≤ 2 * v.d := by
  have hk := V2.leafIs_k h
  have h1 := count_open h rev (qs := ps.map boxOf) (fun q hq => ?_) ?_
  · have e : (leafCerts b rev ps).val = ps.map fun p => (leafBox b rev (boxOf p)).val.isSome := by simp [leafCerts]
    rw [e, List.countP_map]
    rw [List.countP_map] at h1
    simpa [Function.comp_def] using h1
  · obtain ⟨p, h2, rfl⟩ := List.mem_map.1 hq
    exact boxOf_good h (hp p h2)
  · refine List.pairwise_map.2 (ho.imp_of_mem fun {p p'} h1 h2 h3 => ?_)
    obtain ⟨a1, a2, _⟩ := hp p h1
    obtain ⟨b1, b2, _⟩ := hp p' h2
    rw [hk] at a1 a2 b1 b2 h3
    rw [V2.boxOf_eq a1 a2, V2.boxOf_eq b1 b2]
    exact ⟨h3 0 (by omega), h3 1 le_rfl⟩

theorem leafCerts_cost (h : LeafIs n b v) (rev : Bool) (ps : List (List ℕ × List ℕ)) :
    (leafCerts b rev ps).cost ≤ (2 * sig n + 4) * ps.length + 2 := by
  have h1 := cost_traverseL_le (fun p => do let v ← leafBox b rev (boxOf p); return v.isSome) ps (2 * sig n + 3)
    fun p _ => by simpa using leafBox_cost h rev (boxOf p)
  simp only [leafCerts, cost_bind, cost_tick]
  rw [show 2 * sig n + 4 = 2 * sig n + 3 + 1 by omega]
  omega

/-! ### One depth -/

/-- The clauses of `JobCostStmt` for the ask of a leaf. -/
theorem ask_cost (hJ : JobCostStmt) (hp : ParOK n K M D) (h : LeafIs n b v) {a : Ask} (ha : AskOK n b rev a) :
    (∀ x lo hi, (a.job.best (b.selD rev) x lo hi).cost ≤ 4 * (D * sig n)) ∧
      ∀ x, (a.job.top (b.selD rev) x).cost ≤ 5 * (D * sig n) := by
  have hg : OnGrid n (dirW n rev v.old ++ v.next n rev) := by
    have h1 := h.1.grid
    cases rev with
    | false => exact V0.onGrid_sublist h1 (by rw [List.append_assoc]; exact List.sublist_append_right _ _)
    | true =>
      have h2 := V0.onGrid_flip (V0.onGrid_sublist h1 (List.sublist_append_left _ _))
      rwa [V0.flip_append] at h2
  have h1 := hJ n K M D hp _ _ a.job.toReq hg ha.1
  dsimp only at h1
  rw [← V2.ask_job h.1 ha, ← h.1.sel rev] at h1
  exact ⟨h1.2.1, h1.2.2.1⟩

/-- The runs that `leafMid` makes. -/
def midRuns (n : ℕ) (b : Leaf) (v : View) (rev : Bool) (m : Mid) : List Run :=
  (monoRuns (leafDiff b rev m.ask.x) (m.hi n 1 + 1 - m.lo v 1) (m.lo v 1) (m.hi n 1 + 1)).val

/-- At most one run more than breaks. -/
theorem midRuns_length (h : LeafIs n b v) (rev : Bool) {m : Mid} (hle : m.lo v 1 ≤ m.hi n 1) :
    (midRuns n b v rev m).length ≤
      breaks (fun z => v.C n rev m.ask.x z - v.C₀ n rev m.ask.x z) (m.lo v 1) (m.hi n 1) + 1 := by
  have h1 := (V9.monoRuns_part runsAlgStmt (leafDiff b rev m.ask.x) (lo := m.lo v 1) (hi := m.hi n 1 + 1) (by omega) ?_).2
  · simpa only [midRuns, V2.leafDiff_val h, Nat.add_sub_cancel] using h1
  · simp only [V2.leafDiff_val h]
    rcases (V2.leafIs_leafy h rev).2 with h3 | h3
    · exact Or.inl fun y z _ hyz _ => h3 _ _ _ _ le_rfl hyz
    · exact Or.inr fun y z _ hyz _ => h3 _ _ _ _ le_rfl hyz

theorem leafMid_cost (hJ : JobCostStmt) (hp : ParOK n K M D) (h : LeafIs n b v) {m : Mid} (hm : AskOK n b rev m.ask)
    (hl : LbOK n b v rev m) (hr : RbOK n b v rev m) :
    (leafMid n b rev m).cost ≤ 8 * (D * sig n) * (midRuns n b v rev m).length + 3 := by
  have hs := big_sig n
  have hD := Nat.mul_le_mul_right (sig n) hp.D12
  have hhi : m.hi n 1 + 1 < 2 ^ D := by
    have h1 : m.hi n 1 ≤ m.ask.job.box.z1 := by simp only [Mid.hi, rowHi, one_ne_zero, ite_false]; omega
    have h2 := hm.1.2.1
    have h3 := hm.1.2.2.1
    have h4 := hp.grid
    have h5 : 2 ^ (D - 2) * 4 = 2 ^ D := by
      have := hp.D12
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    omega
  have h1 := monoRuns_cost (leafDiff b rev m.ask.x) (fun z => leafDiff_cost h rev m.ask.x z) hhi (m.hi n 1 + 1 - m.lo v 1) (m.lo v 1)
  have h2 := choose_cost (b.selD rev) m.ask ((ask_cost hJ hp h hm).1 m.ask.x) (midRuns n b v rev m)
  have h3 : (sig n + 1 + 2 + D * (sig n + 1 + 1)) ≤ 3 * (D * sig n) := by
    have h4 : D * (sig n + 1 + 1) = D * sig n + D * 2 := by ring
    have h5 : D * 2 ≤ D * sig n := Nat.mul_le_mul_left _ (by omega)
    have h6 : 1 * sig n ≤ D * sig n := Nat.mul_le_mul_right _ (by have := hp.D12; omega)
    omega
  have h4 := Nat.mul_le_mul_right (midRuns n b v rev m).length h3
  have h5 : (4 * (D * sig n) + 1) * (midRuns n b v rev m).length ≤ 5 * (D * sig n) * (midRuns n b v rev m).length :=
    Nat.mul_le_mul_right _ (by omega)
  have h6 : 8 * (D * sig n) * (midRuns n b v rev m).length =
      3 * (D * sig n) * (midRuns n b v rev m).length + 5 * (D * sig n) * (midRuns n b v rev m).length := by ring
  simp only [leafMid, cost_bind, cost_tick, cost_pure, V2.leaf_laneRow h hl hr]
  unfold midRuns at *
  omega

/-- The runs of a batch. -/
theorem sum_runs (h : LeafIs n b v) (rev : Bool) {ms : List Mid} (hle : ∀ m ∈ ms, m.lo v 1 ≤ m.hi n 1)
    (ho : ms.Pairwise fun m m' => m.hi n 1 ≤ m'.lo v 1) : (ms.map fun m => (midRuns n b v rev m).length).sum ≤ ms.length + v.d := by
  obtain ⟨W, hW, h1⟩ := leafIs_word h rev
  have h2 := sum_countP_le W (ms.map fun m => (m.lo v 1, m.hi n 1)) 0
    (fun i hi => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi; exact ⟨Nat.zero_le _, hle m hm⟩) (List.pairwise_map.2 ho)
  have h3 : (ms.map fun m => (midRuns n b v rev m).length).sum ≤
      (ms.map fun m => (W.countP fun a => decide (m.lo v 1 < a ∧ a ≤ m.hi n 1)) + 1).sum :=
    List.sum_le_sum fun m hm => (midRuns_length h rev (hle m hm)).trans
      (Nat.add_le_add_right (breaks_le_countP (h1 m.ask.x) _ _) 1)
  have h4 : W.countP (fun a => decide (0 < a)) ≤ W.length := List.countP_le_length
  rw [List.sum_map_add] at h3
  simp only [List.map_map, Function.comp_def] at h2
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h3
  omega

theorem leafSweep_cost (hJ : JobCostStmt) (hp : ParOK n K M D) (h : LeafIs n b v) {ms : List Mid}
    (hm : ∀ m ∈ ms, AskOK n b rev m.ask ∧ LbOK n b v rev m ∧ RbOK n b v rev m)
    (ho : ms.Pairwise fun m m' => ∀ t ≤ v.k, m.hi n t ≤ m'.lo v t) :
    (leafSweep n b rev ms).cost ≤ 8 * (D * sig n) * (ms.length + v.d) + 4 * ms.length + 2 := by
  have hk := V2.leafIs_k h
  have h1 := sum_runs h rev (fun m h1 => (V2.mid_row factsStmt h.1 (hm m h1).1 (hm m h1).2.1 (hm m h1).2.2).1 1 hk.ge)
    (ho.imp fun h2 => h2 1 hk.ge)
  have h2 : (ms.map fun m => (leafMid n b rev m).cost).sum ≤
      (ms.map fun m => 8 * (D * sig n) * (midRuns n b v rev m).length + 3).sum :=
    List.sum_le_sum fun m h3 => leafMid_cost hJ hp h (hm m h3).1 (hm m h3).2.1 (hm m h3).2.2
  have h3 := Nat.mul_le_mul_left (8 * (D * sig n)) h1
  rw [List.sum_map_add, List.sum_map_mul_left] at h2
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h2
  simp only [leafSweep, cost_bind, cost_tick, cost_traverseL]
  omega

/-! ### The contract -/

theorem leaf_lvlCost (hJ : JobCostStmt) (N : ℕ) (hp : ParOK n K M D) :
    LvlCost n N K (unitU n D) (aC 0) 0 (LeafF n M) (lvlLeaf n) := by
  have hs := big_sig n
  have hu : 12 * sig n ≤ D * sig n := Nat.mul_le_mul_right _ hp.D12
  have hU : 48 * (D * sig n) ≤ unitU n D := by
    have : 4 * D * 12 * sig n ≤ 4 * D * D * sig n := by have := hp.D12; gcongr
    calc 48 * (D * sig n) = 4 * D * 12 * sig n := by ring
      _ ≤ _ := this
      _ = unitU n D := by unfold unitU; ring
  have hUK : 48 * (D * sig n) ≤ unitU n D * K := hU.trans (Nat.le_mul_of_pos_right _ hp.K1)
  refine ⟨fun b v h => (V2.leafIs_k h.1).trans_le hp.K1, ?_, ?_, ?_⟩
  · rintro b v ⟨h, _⟩ _ rev ms hm ho hne _
    have h1 := leafSweep_cost hJ hp h hm ho
    have h2 := Nat.mul_le_mul_right (12 * ms.length + 20 * v.d) hUK
    have h3 : 1 * ms.length ≤ D * sig n * ms.length := Nat.mul_le_mul_right _ (by omega)
    have h4 : 48 * (D * sig n) * (12 * ms.length + 20 * v.d) = 576 * (D * sig n * ms.length) + 960 * (D * sig n * v.d) := by ring
    have h5 : 8 * (D * sig n) * (ms.length + v.d) = 8 * (D * sig n * ms.length) + 8 * (D * sig n * v.d) := by ring
    change (leafSweep n b rev ms).cost ≤ _
    omega
  · rintro b v ⟨h, _⟩ rev a ha
    have h1 := (ask_cost hJ hp h ha).2 a.x
    have h2 : unitU n D ≤ unitU n D * (v.k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos v.k)
    change (leafOld b rev a).cost ≤ _
    simp only [leafOld, cost_bind, cost_tick, cost_pure]
    omega
  · rintro b v ⟨h, _⟩ _ rev ps hps ho _ _
    refine ⟨?_, leafCerts_count h rev hps ho⟩
    have h1 := leafCerts_cost h rev ps
    have h2 := Nat.mul_le_mul_right (2 * ps.length + 2) hUK
    have h3 : (2 * sig n + 4) * ps.length ≤ 48 * (D * sig n) * ps.length := Nat.mul_le_mul_right _ (by omega)
    have h4 : 48 * (D * sig n) * (2 * ps.length + 2) = 2 * (48 * (D * sig n) * ps.length) + 96 * (D * sig n) := by ring
    change (leafCerts b rev ps).cost ≤ _
    omega

end RangeLIS.Corridor.Alg.W2

namespace RangeLIS.Corridor.Alg

/-- The steps of the procedures of a leaf. -/
theorem leafCostStmt (h : JobCostStmt) : LeafCostStmt := fun n K M D hp =>
  ⟨W2.leaf_lvlCost h _ hp, W2.leaf_screenCost n _ K M D hp⟩

end RangeLIS.Corridor.Alg
