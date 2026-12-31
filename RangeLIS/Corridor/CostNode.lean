module

public import RangeLIS.Corridor.CostNodeSweep
public import RangeLIS.Corridor.ValCertsNode
public import RangeLIS.Corridor.ValJob
public import RangeLIS.Corridor.CostArith

/-!
# The steps of a node, `NodeCostStmt`

`nodeSweep_cost`, `nodeOld_cost`, `nodeCerts_cost` (with the number of open pairs), and the statement. One weighted box (`JobCostStmt`) is a hypothesis.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W3

open V4

variable {B : Type} {n N K M D U a F : ℕ} {S : B → View → Prop} {O : Ops B} {b : Node B} {v : View}

/-! ### The unit -/

/-- The unit is much more than one weighted box, and a constant. -/
theorem unit_ge (hp : ParOK n K M D) : 6 * (D * sig n) + 1000 ≤ unitU n D ∧ sig n ≤ D * sig n := by
  have h1 := hp.D12
  have h2 := (W1.sig_ge n).2
  have h3 : 12 * sig n ≤ D * sig n := Nat.mul_le_mul_right _ h1
  have h4 : 12 * (D * sig n) ≤ D * (D * sig n) := Nat.mul_le_mul_right _ h1
  have h5 : unitU n D = 4 * (D * (D * sig n)) := by rw [unitU]; ring
  omega

theorem kids_length (N : NodeIs n S b v) : b.body.length = v.k := by
  obtain ⟨-, us, h1, h2, -⟩ := N
  rw [h1.length_eq, View.k, h2, List.length_map]

/-! ### `nodeSweep` -/

theorem own_le {P U : ℕ} (hU : 4 * P + 16 ≤ U) (k m d : ℕ) (hm : 1 ≤ m) :
    1 + (k + 1) + 3 * (m + 1) + k * (7 * (m + 1) + 1) + ((4 * P + 2) * (m + 2 * d) + 4 * m + 2) ≤ U * (k + 1) * (m + 2 * d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU))
  exact Nat.le.intro (k := 4 * P * k * (1 + m + 2 * d) + 32 * k * d + 9 * k * m + 7 * m + 28 * d) (by ring)

theorem nodeSweep_cost (hJ : JobCostStmt) (hp : ParOK n K M D) (hS : KidDiff S) (G : OpsGood n S O)
    (Q : OpsCost n N (unitU n D) a F S O) (I : NodeIs n S b v) (hK : v.k ≤ K) (hd : 1 ≤ v.d) (rev : Bool) {ms : List Mid}
    (hms : ∀ m ∈ ms, AskOK n b rev m.ask ∧ LbOK n b v rev m ∧ RbOK n b v rev m)
    (ho : ms.Pairwise fun m m' => ∀ t ≤ v.k, m.hi n t ≤ m'.lo v t) (h1 : 1 ≤ ms.length) (hN : ms.length ≤ N) :
    (nodeSweep O n b rev ms).cost ≤ unitU n D * K * (12 * ms.length + 20 * v.d) + 2 * F * v.d := by
  have Fr : Frame n b v := I.1
  obtain ⟨us, u1, u2, u3, u4, -⟩ := kids_all I rev
  have hk := (factsStmt _ n b v Fr rev).1
  have hR : ∀ m ∈ ms.reverse, MidOK n v rev (b.selD rev) m := fun m hm => by
    obtain ⟨a1, a2, a3⟩ := hms m (List.mem_reverse.1 hm)
    have R := rowOK factsStmt Fr a1 a2 a3
    exact ⟨R, fun L hL => laneEnd_at factsStmt jobStmt Fr a1 R hL⟩
  have H : Setup n N (unitU n D) a F (4 * (D * sig n)) S O v rev (b.selD rev) (kidsD b rev).val us ms.reverse :=
    ⟨G, Q, u1, u3, u4, prefix_edits hS I rev, List.pairwise_reverse.2 ho, by rwa [List.length_reverse], fun m hm lo hi => by
      have ha := (hms m (List.mem_reverse.1 hm)).1
      have J := (hJ n K M D hp (dirW n rev v.old) (v.next n rev) m.ask.job.toReq (W1.frame_grid Fr rev) ha.1).2.1
      rw [← Fr.sel rev, ← ha.2.2.2] at J
      exact J m.ask.x lo hi⟩
  have hs : LanesAt n v rev (b.selD rev) ms.reverse 0 (ms.reverse.map (laneStart n)) := by
    refine ⟨List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun m hm => ⟨hR m hm, laneStart_at (hR m hm).1⟩), fun L hL => ?_⟩
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hL
    exact List.isChain_singleton _
  have h := sweepGo_cost H _ 0 _ rfl (Nat.zero_le _) hs
  have hl := (sweepGo_ok G H.are (b.selD rev) H.desc _ 0 _ rfl (Nat.zero_le _) hs.1).length_eq
  have h2 := W1.kidsD_cost b rev
  rw [kids_length I] at h2
  rw [List.drop_zero, List.drop_zero, H.are.1, u2, List.length_reverse, kidSteps, Nat.mul_add, Nat.mul_add] at h
  rw [List.length_reverse, List.drop_zero] at hl
  have h3 := own_le (P := D * sig n) (by have := unit_ge hp; omega : 4 * (D * sig n) + 16 ≤ unitU n D) v.k ms.length v.d h1
  have h4 := sweep_arith (unitU n D) F ms.length hk hK hd
  have hc : (nodeSweep O n b rev ms).cost = 1 + (kidsD b rev).cost + (ms.length + 1) + (ms.length + 1) +
      (sweepGo O n (b.selD rev) rev (kidsD b rev).val (ms.reverse.map (laneStart n))).cost + (ms.length + 1) := by
    simp only [nodeSweep, cost_bind, cost_tick, cost_mapL, val_mapL, W1.revL_val, W1.revL_cost, List.length_reverse, ← hl]
    omega
  rw [hc]
  rw [Nat.mul_assoc 2 F] at h4 ⊢
  omega

/-! ### `nodeOld` -/

theorem oldGo_cost (Q : OpsCost n N U a F S O) (rev : Bool) (x z : ℕ) : ∀ cs : List B, (∀ c ∈ cs, ∃ u, S c u) →
    (oldGo O n rev x z cs).cost ≤ cs.length * (sig n + 2) + 1
  | [], _ => by simp [oldGo]
  | c :: cs, h => by
    have h1 := oldGo_cost Q rev x z cs fun c hc => h c (by simp [hc])
    obtain ⟨u, hu⟩ := h c (by simp)
    have h2 := Q.join c u hu (!rev) (n - headD0 (oldGo O n rev x z cs).val) (n - x) (n - headD0 (oldGo O n rev x z cs).val) (n - x)
    simp only [oldGo, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem nodeOld_cost (hJ : JobCostStmt) (hp : ParOK n K M D) (Q : OpsCost n N (unitU n D) a F S O) (I : NodeIs n S b v) (rev : Bool)
    {k : Ask} (hk : AskOK n b rev k) : (nodeOld O n b rev k).cost ≤ unitU n D * (v.k + 1) := by
  have Fr : Frame n b v := I.1
  obtain ⟨us, u1, -, u3, -⟩ := kids_all I rev
  have J := (hJ n K M D hp (dirW n rev v.old) (v.next n rev) k.job.toReq (W1.frame_grid Fr rev) hk.1).2.2.1
  rw [← Fr.sel rev, ← hk.2.2.2] at J
  have h1 := J k.x
  have h2 := W1.kidsD_cost b rev
  rw [kids_length I] at h2
  have h3 := oldGo_cost Q rev k.x (k.job.top (b.selD rev) k.x).val.2 ((kidsD b rev).val.drop 1) fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hc)
    exact ⟨_, u1.get hi (u1.length_eq ▸ hi)⟩
  have h4 : ((kidsD b rev).val.drop 1).length ≤ v.k := by rw [List.length_drop, u1.length_eq, u3]; exact Nat.sub_le _ _
  have h5 := Nat.mul_le_mul_right (sig n + 2) h4
  have h6 := unit_ge hp
  have h7 : v.k * (sig n + 2) + v.k + 5 * (D * sig n) + 4 ≤ unitU n D * (v.k + 1) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (by omega : 5 * (D * sig n) + sig n + 4 ≤ unitU n D))
    exact Nat.le.intro (k := 5 * (D * sig n) * v.k + v.k + sig n) (by ring)
  have hc : (nodeOld O n b rev k).cost = 1 + (k.job.top (b.selD rev) k.x).cost + (kidsD b rev).cost +
      (oldGo O n rev k.x (k.job.top (b.selD rev) k.x).val.2 ((kidsD b rev).val.drop 1)).cost := by
    simp only [nodeOld, cost_bind, cost_tick, cost_pure]
    cases (kidsD b rev).val <;> simp only [List.drop_nil, List.drop_succ_cons, List.drop_zero] <;> omega
  rw [hc]
  omega

/-! ### `nodeCerts` -/

theorem undecided_eq (vs : List (Option ℤ)) : undecided vs = vs.count none := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    rw [undecided] at ih ⊢
    cases x <;> simp [ih]

theorem certGo_bound (G : ScreenGood n S O.screen) (Q : ScreenCost n N U a F S O.screen) (rev : Bool) {m : ℕ} (hm : m ≤ N) {cs : List B}
    {us : List View} (h : List.Forall₂ S cs us) : ∀ ts : List ((List ℕ × List ℕ) × Bool), V5.PairsK n cs.length (ts.map Prod.fst) →
    ts.length = m → (certGo O rev cs ts).cost ≤ cs.length * (U * (1 + m) + (3 * m + 4)) + F * (us.map View.d).sum + (m + 2) ∧
      (certGo O rev cs ts).val.count false ≤ (ts.map Prod.snd).count false + a * (us.map View.d).sum := by
  induction h with
  | nil =>
    intro ts _ hl
    refine ⟨?_, by rw [V5.certGo_nil]; omega⟩
    simp only [certGo, cost_bind, cost_tick, cost_mapL, hl]
    omega
  | @cons c u cs us hc _ ih =>
    intro ts hts hl
    have hb := hts.boxes
    have hbl : ((ts.map Prod.fst).map boxOf).length = m := by rw [List.length_map, List.length_map, hl]
    obtain ⟨h1, h1'⟩ := Q c u hc rev _ ⟨hb.1, hb.2, hbl.trans_le hm⟩
    have h0 := (G c u hc rev _ hb.1 hb.2).length_eq
    have e : ts.map (fun t => boxOf t.1) = (ts.map Prod.fst).map boxOf := by rw [List.map_map]; rfl
    have hcost : (certGo O rev (c :: cs) ts).cost = 1 + (ts.length + 1) + (O.screen c rev ((ts.map Prod.fst).map boxOf)).cost +
        (min ts.length (O.screen c rev ((ts.map Prod.fst).map boxOf)).val.length + 1) +
        (min ts.length (O.screen c rev ((ts.map Prod.fst).map boxOf)).val.length + 1) +
        (certGo O rev cs (V5.certNext ts (O.screen c rev ((ts.map Prod.fst).map boxOf)).val)).cost := by
      simp only [certGo, cost_bind, cost_tick, cost_mapL, val_mapL, W1.zipL_val, W1.zipL_cost, List.length_zip, e, V5.certNext]
      omega
    rw [hcost, V5.certGo_cons]
    rw [undecided_eq] at h1'
    rw [hbl] at h1 h0
    generalize (O.screen c rev ((ts.map Prod.fst).map boxOf)).val = vs at h1' h0 ⊢
    have hnl : (V5.certNext ts vs).length = m := by rw [V5.certNext, List.length_map, List.length_zip, hl, ← h0, Nat.min_self]
    obtain ⟨h2, h2'⟩ := ih (V5.certNext ts vs) (hts.next vs) hnl
    have h3 := V5.count_and_le (fun t : (List ℕ × List ℕ) × Bool => t.2) Option.isSome ts vs
    rw [V5.count_isSome] at h3
    have h4 : (V5.certNext ts vs).map Prod.snd = (ts.zip vs).map fun t => t.1.2 && t.2.isSome := by simp [V5.certNext]
    rw [h4] at h2'
    have h5 : (ts.map fun t => t.2) = ts.map Prod.snd := rfl
    rw [h5] at h3
    rw [List.map_cons, List.sum_cons, Nat.mul_add F, Nat.mul_add a, List.length_cons, Nat.add_mul cs.length, Nat.one_mul]
    constructor <;> omega

theorem nodeCerts_cost (hp : ParOK n K M D) (G : ScreenGood n S O.screen) (Q : ScreenCost n N (unitU n D) a F S O.screen)
    (I : NodeIs n S b v) (hK : v.k ≤ K) (rev : Bool) {ps : List (List ℕ × List ℕ)} (hps : ∀ p ∈ ps, PairOK n v p)
    (ho : ps.Pairwise fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) (hN : ps.length ≤ N) :
    (nodeCerts O b rev ps).cost ≤ unitU n D * K * (2 * ps.length + 2) + F * v.d ∧
      (nodeCerts O b rev ps).val.countP (fun c => !c) ≤ a * v.d := by
  obtain ⟨us, u1, u2, u3, -⟩ := kids_all I rev
  have hl : (kidsD b rev).val.length = v.k := u1.length_eq.trans u3
  obtain ⟨h1, h2⟩ := certGo_bound G Q rev hN u1 (ps.map fun p => (p, true)) (by rw [V5.map_fst_flag, hl]; exact ⟨hps, ho⟩)
    (by rw [List.length_map])
  rw [u2, hl] at h1
  rw [u2] at h2
  constructor
  · have h3 := W1.kidsD_cost b rev
    rw [kids_length I] at h3
    have h4 := (unit_ge hp).1
    have h5 : 1 ≤ K := hp.K1
    have h6 : v.k * (unitU n D * (1 + ps.length) + (3 * ps.length + 4)) + v.k + 2 * ps.length + 5 ≤
        unitU n D * K * (2 * ps.length + 2) := by
      have h7 := Nat.mul_le_mul_right (unitU n D * (1 + ps.length) + (3 * ps.length + 4)) hK
      have h8 : K * (unitU n D * (1 + ps.length) + (3 * ps.length + 4)) + K + 2 * ps.length + 5 ≤
          unitU n D * K * (2 * ps.length + 2) := by
        obtain ⟨V, hV⟩ : ∃ V, unitU n D = 1000 + V := ⟨unitU n D - 1000, by omega⟩
        obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le h5
        rw [hV]
        exact Nat.le.intro (k := 995 * K' * ps.length + 995 * K' + 995 * ps.length + 990 + V * (1 + K') * (1 + ps.length)
          + 2 * K' * ps.length) (by ring)
      omega
    simp only [nodeCerts, cost_bind, cost_tick, cost_mapL, val_mapL]
    omega
  · have e : (fun c : Bool => !c) = (· == false) := by funext c; cases c <;> rfl
    have h4 : ((ps.map fun p => (p, true)).map Prod.snd).count false = 0 := by
      rw [List.map_map, List.count_eq_zero]; simp
    rw [e, V5.nodeCerts_val]
    rw [h4, Nat.zero_add] at h2
    exact h2

end W3

open W3

/-- **`NodeCostStmt`**, from the steps of one weighted box. -/
theorem nodeCostStmt (hJ : JobCostStmt) : NodeCostStmt := fun _ _ _ _ _ _ _ _ _ hp hS G Q =>
  ⟨fun _ _ h => h.2.1,
    fun _ _ h hd rev _ hms ho h1 hN => nodeSweep_cost hJ hp hS G Q h.1 h.2.1 hd rev hms ho h1 hN,
    fun _ _ h rev _ hk => nodeOld_cost hJ hp Q h.1 rev hk,
    fun _ _ h _ rev _ hps ho _ hN => nodeCerts_cost hp G.screen Q.screen h.1 h.2.1 rev hps ho hN⟩

end RangeLIS.Corridor.Alg
