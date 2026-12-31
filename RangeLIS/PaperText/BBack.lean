import RangeLIS.PaperText.BContract

set_option linter.style.longLine false

/-!
# lem:back (Section 15 of paper 1)

One round of Paths at a node is `nodeSweep` of the library. `sweepCalls` lists the calls that it makes at the children: for each child the requests given to
Gains, and the requests with starts given to Ends. `lem_back_calls`: the steps of the round are at most the steps of these calls and of passes over the
lists. Library: `AlgDefsPaths.lean`, `ValSweep*.lean`, `CostNodeRuns.lean`.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg Steps

variable {B : Type} {n : ℕ} {S : B → Alg.View → Prop} {O : Ops B} {v : Alg.View} {rev : Bool}

/-- The calls at one child: the requests for Gains, and the requests with their starts for Ends. -/
structure Call (B : Type) where
  kid : B
  gains : List Req
  ends : List (Req × ℕ)

/-- The calls that `sweepGo` makes at the children `cs`, when the middle asks are in the state `ls`. -/
def sweepCalls (O : Ops B) (n : ℕ) (s : Split) (rev : Bool) : List B → List Lane → List (Call B)
  | [], _ => []
  | c :: cs, ls =>
    let qs := ls.map (laneReq n cs.isEmpty)
    let ls' := (ls.zip (O.profiles c (!rev) qs).val).map (laneNext n cs.isEmpty)
    let ps := (sweepGo O n s rev cs ls').val
    ⟨c, qs, (qs.zip ps).map fun t : Req × Path => (t.1, n - headD0 t.2.bd)⟩ :: sweepCalls O n s rev cs ls'

/-- The steps of a call of Gains and of a call of Ends. -/
def Call.cost (O : Ops B) (rev : Bool) (c : Call B) : ℕ := (O.profiles c.kid (!rev) c.gains).cost + (O.points c.kid (!rev) c.ends).cost

/-- What lem:back says about the calls at one child. -/
structure Call.Small (O : Ops B) (rev : Bool) (N H : ℕ) (c : Call B) : Prop where
  gains : c.gains.length = N
  ends : c.ends.map Prod.fst = c.gains
  delta : (c.gains.map fun q => q.runs.length).sum ≤ H
  returned : ((O.profiles c.kid (!rev) c.gains).val.map List.length).sum ≤ H

theorem lanes_le {md : List Mid} (hd : md.Pairwise fun m m' => ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t)
    (hE : ∀ t, ∃ e ≤ v.d, Edits e (((v.dirKids n rev).take t).flatMap Prod.fst) (((v.dirKids n rev).take t).flatMap Prod.snd))
    {s : Split} {t : ℕ} (ht : t ≤ v.k) {ls : List Lane} (h : W3.LanesAt n v rev s md t ls) : W3.laneRuns ls ≤ md.length + 2 * v.d := by
  obtain ⟨e, he, E⟩ := hE t
  have := W3.lanes_runs hd ht (h.1.imp fun _ _ h => ⟨h.1.1, h.2⟩) h.2 E
  rw [W3.laneRuns]; omega

/-- The counts for the children from number `t` on. -/
theorem sweepCalls_ok (G : OpsGood n S O) {kids : List B} (K : V4.KidsAre n S v rev kids) (s : Split) {md : List Mid}
    (hd : md.Pairwise fun m m' => ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t)
    (hE : ∀ t, ∃ e ≤ v.d, Edits e (((v.dirKids n rev).take t).flatMap Prod.fst) (((v.dirKids n rev).take t).flatMap Prod.snd)) :
    ∀ (cs : List B) (t : ℕ) (ls : List Lane), cs = kids.drop t → t ≤ v.k → W3.LanesAt n v rev s md t ls →
      (sweepCalls O n s rev cs ls).map Call.kid = cs ∧
      (∀ c ∈ sweepCalls O n s rev cs ls, c.Small O rev md.length (md.length + 2 * v.d)) ∧
      ∃ ls', W3.LanesAt n v rev s md v.k ls' ∧ (sweepGo O n s rev cs ls).cost ≤
        ((sweepCalls O n s rev cs ls).map (Call.cost O rev)).sum + cs.length * (7 * (md.length + 1) + 1) +
          (1 + (traverseL (laneEnd n s) ls').cost) := by
  intro cs
  induction cs with
  | nil =>
    intro t ls hc ht hl
    have h1 : kids.length ≤ t := List.drop_eq_nil_iff.1 hc.symm
    obtain rfl : t = v.k := by have := K.1; omega
    exact ⟨rfl, by simp [sweepCalls], ls, hl, by simp [sweepGo, sweepCalls]⟩
  | cons c cs ih =>
    intro t ls hc ht hl
    have htk : t < kids.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (not_lt.1 h)] at hc
      exact List.cons_ne_nil _ _ hc
    have ht' : t < v.k := K.1 ▸ htk
    rw [List.drop_eq_getElem_cons htk] at hc
    obtain ⟨hc1, hc2⟩ := List.cons.inj hc
    obtain ⟨u, hu, Ku⟩ := K.2 t htk
    rw [← hc1] at hu
    have hlast : cs.isEmpty = true ↔ t + 1 = v.k := by
      have := K.1
      rw [List.isEmpty_iff, hc2, List.drop_eq_nil_iff]; omega
    have hq := V4.F₂.map (Q := fun m q => V4.RowOK n v rev m ∧ V4.ReqAt n v rev t m q) (f := laneReq n cs.isEmpty) hl.1
      fun m L h => ⟨h.1.1, V4.laneReq_at h.1.1 h.2 ht' hlast⟩
    have g := G.profiles c u hu (!rev) (ls.map (laneReq n cs.isEmpty))
      (fun q hq' => by obtain ⟨m, -, h1, h2⟩ := V4.F₂.mem hq q hq'; exact h2.ok h1 ht')
      (List.pairwise_map.2 (V4.F₂.pairwise hq hd fun _ _ _ _ h1 h2 h => V4.ReqAt.before h ht' h1.2 h2.2))
    have hlen := hl.1.length_eq
    have hgl : (O.profiles c (!rev) (ls.map (laneReq n cs.isEmpty))).val.length = ls.length := by rw [← g.length_eq, List.length_map]
    have hn : W3.LanesAt n v rev s md (t + 1)
        ((ls.zip (O.profiles c (!rev) (ls.map (laneReq n cs.isEmpty))).val).map (laneNext n cs.isEmpty)) := by
      refine ⟨V4.F₂.map (V4.F₂.zip hl.1 g) fun m L h => ⟨h.1.1, V4.laneNext_at h.1.1.1 h.1.2 ht' hlast Ku h.2.1⟩, W3.chain_next _ fun rs hrs => ?_⟩
      obtain ⟨q, -, h⟩ := V4.F₂.mem g rs hrs
      exact h.2
    have hr := lanes_le hd hE ht' hn
    rw [W3.runs_next _ hgl] at hr
    have hh := lanes_le hd hE ht hl
    rw [← W3.supply_req (n := n) cs.isEmpty] at hh
    have hp := (V4.sweepGo_ok G K s hd cs (t + 1) _ hc2 ht' hn.1).length_eq
    obtain ⟨i1, i2, ls'', i3, i4⟩ := ih (t + 1) _ hc2 ht' hn
    refine ⟨?_, fun c' hc' => ?_, ls'', i3, ?_⟩
    · simp only [sweepCalls, List.map_cons, i1]
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · refine ⟨by simp [hlen], ?_, hh, hr⟩
        simp only [List.map_map]
        exact List.map_fst_zip (by rw [List.length_map, ← hlen]; exact hp.le)
      · exact i2 c' hc'
    · simp only [sweepGo, cost_bind, cost_tick, cost_mapL, val_mapL, W1.zipL_val, W1.zipL_cost, List.length_zip, sweepCalls, List.map_cons,
        List.sum_cons, List.length_cons, Call.cost]
      rw [hgl, ← hp, List.length_map, ← hlen, Nat.min_self]
      simp only [Nat.add_mul, Nat.one_mul]
      have i5 := Nat.min_le_left md.length (O.points c (!rev) (List.map (fun t : Req × Path => (t.1, n - headD0 t.2.bd))
        ((List.map (laneReq n cs.isEmpty) ls).zip (sweepGo O n s rev cs (List.map (laneNext n cs.isEmpty)
          (ls.zip (O.profiles c (!rev) (List.map (laneReq n cs.isEmpty) ls)).val))).val))).val.length
      omega

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg Steps B

/-- lem:back, first sentence. "If thm:contract holds for the children, then (paths) holds for the node." The children are of any kind `S` with any
procedures `O` that keep the contract (`OpsGood`: the right answers of Screen, Ends, Gains and of a query to the stored selector). `d ≥ 1` is not needed.
Difference: none. -/
theorem lem_back {B : Type} {n : ℕ} {S : B → Alg.View → Prop} {O : Ops B} (hO : OpsGood n S O) {b : Node B} {v : Alg.View} (h : NodeIs n S b v)
    (rev : Bool) (as : List (Req × ℕ)) (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a) :
    List.Forall₂ (fun a p => (p.bd.length = v.k + 1 ∧ CanP n v rev a (bdF p.bd)) ∧ p.score = gP n v rev a.1 a.2)
      as (paths (lvlNode O n) b rev (as.map (withSel b rev))).val := by
  have hs := sweepStmt factsStmt kidsStmt jobStmt _ n _ _ hO
  exact paths_contract (bisectStmt factsStmt _ n _ _ ⟨fun _ _ h => h.1, hs.1, hs.2, nodeCertsStmt factsStmt kidsStmt _ n _ _ hO.screen⟩)
    h.1 h rev as ho ha

variable {n j : ℕ} {b : Blk (j + 1)} {v : Alg.View}

/-- The calls of one round of Paths with the middle asks `ms` at a node of level `j+1`. -/
def roundCalls (n j : ℕ) (b : Blk (j + 1)) (rev : Bool) (ms : List Mid) : List (Call (Blk j)) :=
  sweepCalls (ops n j) n (b.selD rev) rev (kidsD b rev).val (ms.reverse.map (laneStart n))

/-- lem:back, the counts. "A round with `N'` middle asks makes one call of Gains and at most one call of Ends at each child. In each of these calls there are
`N'` requests, their functions `δ` have at most `N'+2d` runs together, and so have the functions that Gains returns." `ms` are the middle asks with the
paths of the asks next to their groups (`LbOK`, `RbOK`), and between two of them there is a known path (the condition on `hi`, `lo`, see `mids_before`).
The last part: the steps of the round are at most those of these calls, of seven passes over the lists for each child, and of the last cut (`laneEnd`).
Difference: the program calls Ends also at the first child, where the answer is `x`; the text does not need this call. -/
theorem lem_back_calls (h : Is n (j + 1) b v) (rev : Bool) {ms : List Mid} (hms : ∀ m ∈ ms, AskOK n b rev m.ask ∧ LbOK n b v rev m ∧ RbOK n b v rev m)
    (ho : ms.Pairwise fun m m' => ∀ t ≤ v.k, m.hi n t ≤ m'.lo v t) :
    (roundCalls n j b rev ms).map Call.kid = (kidsD b rev).val ∧ (kidsD b rev).val.length = v.k ∧
    (∀ c ∈ roundCalls n j b rev ms, c.Small (ops n j) rev ms.length (ms.length + 2 * v.d)) ∧
    ∃ ls, W3.laneRuns ls ≤ ms.length + 2 * v.d ∧
      (sweepGo (ops n j) n (b.selD rev) rev (kidsD b rev).val (ms.reverse.map (laneStart n))).cost ≤
        ((roundCalls n j b rev ms).map (Call.cost (ops n j) rev)).sum + v.k * (7 * (ms.length + 1) + 1) +
          (1 + (traverseL (laneEnd n (b.selD rev)) ls).cost) := by
  obtain ⟨K, M, hF⟩ := exists_isF n (j + 1) b v h
  have hE := W3.prefix_edits (IsF.diff j) (hF K M le_rfl le_rfl).1 rev
  have F := is_frame h
  have hK := V4.kidsAre kidsStmt h rev
  have hR : ∀ m ∈ ms.reverse, V4.MidOK n v rev (b.selD rev) m := fun m hm => by
    obtain ⟨a1, a2, a3⟩ := hms m (List.mem_reverse.1 hm)
    have R := V4.rowOK factsStmt F a1 a2 a3
    exact ⟨R, fun L hL => V4.laneEnd_at factsStmt jobStmt F a1 R hL⟩
  have hs : W3.LanesAt n v rev (b.selD rev) ms.reverse 0 (ms.reverse.map (laneStart n)) := by
    refine ⟨List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun m hm => ⟨hR m hm, V4.laneStart_at (hR m hm).1⟩), fun L hL => ?_⟩
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hL
    exact List.isChain_singleton _
  have hd := List.pairwise_reverse.2 ho
  obtain ⟨h1, h2, ls, h3, h4⟩ := sweepCalls_ok (opsStmt n j) hK (b.selD rev) hd hE (kidsD b rev).val 0 _ List.drop_zero.symm (Nat.zero_le _) hs
  have h5 := lanes_le hd hE le_rfl h3
  rw [List.length_reverse] at h2 h4 h5
  rw [hK.1] at h4
  exact ⟨h1, hK.1, h2, ls, h5, h4⟩

/-- The answers of such a round are the canonical paths of the middle asks, with their values. -/
theorem round_right (h : Is n (j + 1) b v) (rev : Bool) {ms : List Mid} (hms : ∀ m ∈ ms, AskOK n b rev m.ask ∧ LbOK n b v rev m ∧ RbOK n b v rev m)
    (ho : ms.Pairwise fun m m' => ∀ t ≤ v.k, m.hi n t ≤ m'.lo v t) :
    List.Forall₂ (fun m p => (p.bd.length = v.k + 1 ∧ CanP n v rev (m.ask.job.toReq, m.ask.x) (bdF p.bd)) ∧ p.score = gP n v rev m.ask.job.toReq m.ask.x)
      ms (nodeSweep (ops n j) n b rev ms).val :=
  ((sweepStmt factsStmt kidsStmt jobStmt _ n _ _ (opsStmt n j)).1 b v h rev ms hms ho).imp fun _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩

end RangeLIS.PaperText
