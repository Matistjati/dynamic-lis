module

public import RangeLIS.Corridor.CostNodeRuns

/-!
# The steps of one depth at a node

`sweepGo_cost`: the sweep from child `t` on, by induction on the remaining children, along the invariant of `ValSweep*.lean` (`LaneAt`) and the fact that
neighbouring runs of a lane differ. With `m` midpoints and `d` edits every child gets `m` requests with at most `m + 2 d` runs, twice.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W3

open Steps V4

variable {B : Type} {n N U a F : ℕ} {S : B → View → Prop} {O : Ops B} {v : View} {rev : Bool}

/-- Neighbouring runs have different values. -/
def Chain (rs : List Run) : Prop := rs.IsChain fun r s => r.val ≠ s.val

/-- The runs of all lanes. -/
def laneRuns (ls : List Lane) : ℕ := (ls.map fun L => L.runs.length).sum

theorem choose_cost (s : Split) (k : Ask) {c : ℕ} (h : ∀ lo hi, (k.job.best s k.x lo hi).cost ≤ c) :
    ∀ rs : List Run, (choose s k rs).cost ≤ (c + 1) * rs.length + 1
  | [] => by simp [choose]
  | r :: rs => by
    have h1 := choose_cost s k h rs
    have h2 := h r.lo r.hi
    simp only [choose, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem laneEnd_cost (s : Split) (L : Lane) {c : ℕ} (h : ∀ lo hi, (L.ask.job.best s L.ask.x lo hi).cost ≤ c) :
    (laneEnd n s L).cost ≤ (c + 2) * L.runs.length + 3 := by
  have h1 := choose_cost s L.ask h (L.runs.map (Run.flip n))
  rw [List.length_map] at h1
  simp only [laneEnd, cost_bind, cost_tick, cost_pure, cost_mapL, val_mapL, Nat.add_mul] at h1 ⊢
  omega

theorem lastRow_cost (s : Split) {c : ℕ} (ls : List Lane) (h : ∀ L ∈ ls, ∀ lo hi, (L.ask.job.best s L.ask.x lo hi).cost ≤ c) :
    (traverseL (laneEnd n s) ls).cost ≤ (c + 2) * laneRuns ls + 4 * ls.length + 1 := by
  refine (W1.traverseL_cost_sum _ (fun L => (c + 2) * L.runs.length + 3) ls fun L hL => laneEnd_cost s L (h L hL)).trans ?_
  have e : (ls.map fun L => (c + 2) * L.runs.length + 3).sum = (c + 2) * laneRuns ls + 3 * ls.length := by
    rw [laneRuns]
    induction ls with
    | nil => rfl
    | cons L ls ih =>
      have := ih fun L hL => h L (by simp [hL])
      simp only [List.map_cons, List.sum_cons, List.length_cons, this]
      ring
  omega

/-! ### What one child gets and gives -/

/-- The steps of one child: seven passes over the lanes, `profiles` and `points`. -/
def kidSteps (U m H : ℕ) : ℕ := 7 * (m + 1) + 1 + 2 * U * (1 + m + H + H) + 2 * U * (1 + m + H)

theorem supply_req (last : Bool) (ls : List Lane) : supply (ls.map (laneReq n last)) = laneRuns ls := by
  rw [supply, laneRuns, List.map_map]; rfl

theorem runs_next (last : Bool) {ls : List Lane} {got : List (List Run)} (h : got.length = ls.length) :
    laneRuns ((ls.zip got).map (laneNext n last)) = returned got := by
  rw [laneRuns, returned, List.map_map]
  have e : (fun L : Lane => L.runs.length) ∘ laneNext n last = List.length ∘ Prod.snd := rfl
  rw [e, ← List.map_map, List.map_snd_zip h.le]

theorem chain_next (last : Bool) {ls : List Lane} {got : List (List Run)} (h : ∀ rs ∈ got, Chain rs) :
    ∀ L ∈ (ls.zip got).map (laneNext n last), Chain L.runs := by
  intro L hL
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hL
  exact h _ (List.of_mem_zip (show (p.1, p.2) ∈ _ from hp)).2

theorem map_box (l : List (Req × ℕ)) : (l.map fun q => q.1.box) = (l.map Prod.fst).map Req.box := by rw [List.map_map]; rfl

/-- Everything the steps of a sweep depend on. `md`: the midpoints, in descending order; `us`: what the children stand for. -/
structure Setup (n N U a F c : ℕ) (S : B → View → Prop) (O : Ops B) (v : View) (rev : Bool) (s : Split) (kids : List B) (us : List View)
    (md : List Mid) : Prop where
  good : OpsGood n S O
  cost : OpsCost n N U a F S O
  kids : List.Forall₂ S kids us
  len : us.length = v.k
  kid : ∀ t (h : t < us.length), KidOK n v rev t us[t]
  edits : ∀ t, ∃ e ≤ v.d, Edits e (((v.dirKids n rev).take t).flatMap Prod.fst) (((v.dirKids n rev).take t).flatMap Prod.snd)
  desc : md.Pairwise fun m m' => ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t
  small : md.length ≤ N
  best : ∀ m ∈ md, ∀ lo hi, (m.ask.job.best s m.ask.x lo hi).cost ≤ c

variable {c : ℕ} {s : Split} {kids : List B} {us : List View} {md : List Mid}

theorem Setup.are (H : Setup n N U a F c S O v rev s kids us md) : KidsAre n S v rev kids := by
  have h := H.kids.length_eq
  exact ⟨h.trans H.len, fun t ht => ⟨us[t], H.kids.get ht (h ▸ ht), H.kid t (h ▸ ht)⟩⟩

/-- The invariant at boundary `t`. -/
def LanesAt (n : ℕ) (v : View) (rev : Bool) (s : Split) (md : List Mid) (t : ℕ) (ls : List Lane) : Prop :=
  List.Forall₂ (fun m L => MidOK n v rev s m ∧ LaneAt n v rev t m L) md ls ∧ ∀ L ∈ ls, Chain L.runs

theorem Setup.runs (H : Setup n N U a F c S O v rev s kids us md) {t : ℕ} (ht : t ≤ v.k) {ls : List Lane} (h : LanesAt n v rev s md t ls) :
    laneRuns ls ≤ md.length + 2 * v.d := by
  obtain ⟨e, he, E⟩ := H.edits t
  have := lanes_runs H.desc ht (h.1.imp fun _ _ h => ⟨h.1.1, h.2⟩) h.2 E
  rw [laneRuns]
  omega

/-- **The steps of the sweep** from child `t` on. -/
theorem sweepGo_cost (H : Setup n N U a F c S O v rev s kids us md) : ∀ (cs : List B) (t : ℕ) (ls : List Lane), cs = kids.drop t →
    t ≤ v.k → LanesAt n v rev s md t ls → (sweepGo O n s rev cs ls).cost ≤
      cs.length * kidSteps U md.length (md.length + 2 * v.d) + 2 * (F * ((us.drop t).map View.d).sum) +
        ((c + 2) * (md.length + 2 * v.d) + 4 * md.length + 2) := by
  have K := H.are
  have hku := H.kids.length_eq
  have hk := K.1
  intro cs
  induction cs with
  | nil =>
    intro t ls hc ht hl
    have h1 : kids.length ≤ t := List.drop_eq_nil_iff.1 hc.symm
    have h2 : t = v.k := by omega
    subst h2
    have h3 := lastRow_cost (n := n) s ls fun L hL lo hi => by
      obtain ⟨m, hm, -, h⟩ := F₂.mem hl.1 L hL
      rw [h.ask]
      exact H.best m hm lo hi
    have h4 := Nat.mul_le_mul_left (c + 2) (H.runs le_rfl hl)
    have h5 := hl.1.length_eq
    simp only [sweepGo, cost_bind, cost_tick]
    omega
  | cons k cs ih =>
    intro t ls hc ht hl
    have htk : t < kids.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (not_lt.1 h)] at hc
      exact List.cons_ne_nil _ _ hc
    have ht' : t < v.k := hk ▸ htk
    have htu : t < us.length := hku ▸ htk
    rw [List.drop_eq_getElem_cons htk] at hc
    obtain ⟨hc1, hc2⟩ := List.cons.inj hc
    have hu : S k us[t] := hc1 ▸ H.kids.get htk htu
    have Ku := H.kid t htu
    have hlast : cs.isEmpty = true ↔ t + 1 = v.k := by
      rw [List.isEmpty_iff, hc2, List.drop_eq_nil_iff]; omega
    -- the requests
    have hq : List.Forall₂ (fun m q => RowOK n v rev m ∧ ReqAt n v rev t m q) md (ls.map (laneReq n cs.isEmpty)) :=
      F₂.map hl.1 fun m L h => ⟨h.1.1, laneReq_at h.1.1 h.2 ht' hlast⟩
    have hok : ∀ q ∈ ls.map (laneReq n cs.isEmpty), ReqOK n q := fun q hq' => by
      obtain ⟨m, -, h1, h2⟩ := F₂.mem hq q hq'; exact h2.ok h1 ht'
    have hbef : ((ls.map (laneReq n cs.isEmpty)).map Req.box).Pairwise Box.Before :=
      List.pairwise_map.2 (F₂.pairwise hq H.desc fun _ _ _ _ h1 h2 h => ReqAt.before h ht' h1.2 h2.2)
    have hlen := hl.1.length_eq
    have hbox : BoxesOK n N ((ls.map (laneReq n cs.isEmpty)).map Req.box) := by
      refine ⟨fun q hq' => ?_, hbef, by simpa [← hlen] using H.small⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq'
      have := hok r hr
      exact ⟨this.1, this.2.1.trans this.2.2.1⟩
    -- the answers of `profiles`, and the lanes after them
    have g := H.good.profiles k _ hu (!rev) (ls.map (laneReq n cs.isEmpty)) hok hbef
    have gc := H.cost.profiles k _ hu (!rev) (ls.map (laneReq n cs.isEmpty)) hok hbox
    have hgl : (O.profiles k (!rev) (ls.map (laneReq n cs.isEmpty))).val.length = ls.length := by
      rw [← g.length_eq, List.length_map]
    have hn : LanesAt n v rev s md (t + 1)
        ((ls.zip (O.profiles k (!rev) (ls.map (laneReq n cs.isEmpty))).val).map (laneNext n cs.isEmpty)) := by
      refine ⟨F₂.map (F₂.zip hl.1 g) fun m L h => ⟨h.1.1, laneNext_at h.1.1.1 h.1.2 ht' hlast Ku h.2.1⟩, chain_next _ fun rs hrs => ?_⟩
      obtain ⟨q, -, h⟩ := F₂.mem g rs hrs
      exact h.2
    have hr := H.runs ht' hn
    rw [runs_next _ hgl] at hr
    have hh := H.runs ht hl
    rw [← supply_req (n := n) cs.isEmpty] at hh
    -- the rest of the sweep, and the way back
    have hp := sweepGo_ok H.good K s H.desc cs (t + 1) _ hc2 ht' hn.1
    have hr' := ih (t + 1) _ hc2 ht' hn
    have hi := F₂.map (Q := fun m (i : Req × ℕ) => (RowOK n v rev m ∧ ReqAt n v rev t m i.1) ∧ i.1.box.x0 ≤ i.2 ∧ i.2 ≤ i.1.box.x1)
      (f := fun t : Req × Path => (t.1, n - headD0 t.2.bd)) (F₂.both hq hp) fun m i h => ⟨h.1, BackAt.start h.1.2 h.2⟩
    have hpl := hp.length_eq
    set qs := ls.map (laneReq n cs.isEmpty) with hqs
    set got := (O.profiles k (!rev) qs).val with hgot
    set ls' := (ls.zip got).map (laneNext n cs.isEmpty) with hls'
    set ps := (sweepGo O n s rev cs ls').val with hps
    have hql : qs.length = md.length := by rw [hqs, List.length_map, hlen]
    have e1 : ((qs.zip ps).map fun t : Req × Path => (t.1, n - headD0 t.2.bd)).map Prod.fst = qs := by
      rw [List.map_map]
      exact List.map_fst_zip (by omega)
    have pc := H.cost.points k _ hu (!rev) _
      (fun i hi' => by obtain ⟨m, -, h1, h2⟩ := F₂.mem hi i hi'; exact ⟨h1.2.ok h1.1 ht', h2⟩)
      (by rw [map_box, e1]; exact hbox)
    rw [e1, List.length_map, List.length_zip, hql, ← hpl, Nat.min_self] at pc
    rw [hql] at gc
    have e2 : ((us.drop t).map View.d).sum = us[t].d + ((us.drop (t + 1)).map View.d).sum := by
      rw [List.drop_eq_getElem_cons htu, List.map_cons, List.sum_cons]
    have m1 : 2 * U * (1 + md.length + supply qs + returned got) ≤
        2 * U * (1 + md.length + (md.length + 2 * v.d) + (md.length + 2 * v.d)) := Nat.mul_le_mul_left _ (by omega)
    have m2 : 2 * U * (1 + md.length + supply qs) ≤ 2 * U * (1 + md.length + (md.length + 2 * v.d)) := Nat.mul_le_mul_left _ (by omega)
    have hcost : (sweepGo O n s rev (k :: cs) ls).cost ≤ 1 + (ls.length + 1) + (O.profiles k (!rev) qs).cost + (ls.length + 1) +
        (ls.length + 1) + (sweepGo O n s rev cs ls').cost + (qs.length + 1) + (qs.length + 1) +
        (O.points k (!rev) ((qs.zip ps).map fun t : Req × Path => (t.1, n - headD0 t.2.bd))).cost + (ps.length + 1) + (ps.length + 1) := by
      simp only [sweepGo, cost_bind, cost_tick, cost_mapL, val_mapL, W1.zipL_val, W1.zipL_cost, List.length_zip]
      simp only [← hqs, ← hgot, ← hls', ← hps]
      omega
    rw [e2, Nat.mul_add, List.length_cons, Nat.add_mul, Nat.one_mul, kidSteps]
    rw [kidSteps] at hr'
    generalize cs.length * (7 * (md.length + 1) + 1 + 2 * U * (1 + md.length + (md.length + 2 * v.d) + (md.length + 2 * v.d)) +
      2 * U * (1 + md.length + (md.length + 2 * v.d))) = X at hr' ⊢
    omega

end RangeLIS.Corridor.Alg.W3
