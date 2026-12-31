import RangeLIS.Machine.SafeAskProf

/-!
# Word-size conditions of a query (9): one depth at a node

`OpsSafe n c S O D`: the operations `O` of the children are safe (`D` are their conditions) under their contracts (`OpsGood` in `AlgSpec.lean`), with values at most `n` and a cost at most `c`.

`nodeSweep_safe`: then the sweep of a node is safe under its contract, **whatever the weights of the request to the node are**: the values in the requests to the children are at most `n`
(`ReqAt.small`), so the bound does not grow with the depth. `sweep_step`: one child of the sweep: the requests and the questions that it gets satisfy the contracts, and the lanes go on. This is
the step of `V4.sweepGo_ok` with the conditions of the calls kept.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ} {B : Type}

/-- The operations of a height are safe under their contracts. -/
structure OpsSafe (n c : ℕ) (S : B → Alg.View → Prop) (O : Ops B) (D : Doms B) : Prop where
  join : ∀ b v, S b v → ∀ rev x y lo hi, D.join b rev x y lo hi
  screen : ScreenSafe n c S O.screen D.screen
  points : ∀ b v, S b v → ∀ rev (qs : List (Req × ℕ)), (∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1) → (qs.map fun q => q.1.box).Pairwise Box.Before →
    (∀ q ∈ qs, Light n q.1.runs) → (O.points b rev qs).cost ≤ c → D.points b rev qs
  profiles : ∀ b v, S b v → ∀ rev (qs : List Req), (∀ q ∈ qs, ReqOK n q) → (qs.map Req.box).Pairwise Box.Before →
    (∀ q ∈ qs, Light n q.runs) → (O.profiles b rev qs).cost ≤ c → D.profiles b rev qs

variable {S : B → Alg.View → Prop} {O : Ops B} {D : Doms B} {v : Alg.View} {rev : Bool}

/-- What the sweep keeps: the lanes `ls` of the midpoints `md` at boundary `t`. -/
def Lanes (n : ℕ) (v : Alg.View) (rev : Bool) (s : Split) (t : ℕ) (md : List Mid) (ls : List Lane) : Prop :=
  List.Forall₂ (fun m L => V4.MidOK n v rev s m ∧ V4.LaneAt n v rev t m L) md ls

/-- **One child of the sweep.** -/
theorem sweep_step (G : OpsGood n S O) {C : Type} {b : Block C} (F : Frame n b v) {kids : List B} (K : V4.KidsAre n S v rev kids) (s : Split) {md : List Mid}
    (hd : md.Pairwise fun m m' => ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t) {t : ℕ} {ls : List Lane} {k : B} {cs : List B} (hc : k :: cs = kids.drop t) (hl : Lanes n v rev s t md ls) :
    ∃ u, S k u ∧ cs = kids.drop (t + 1) ∧ t + 1 ≤ v.k ∧
      ((∀ q ∈ ls.map (laneReq n cs.isEmpty), ReqOK n q ∧ Light n q.runs) ∧ ((ls.map (laneReq n cs.isEmpty)).map Req.box).Pairwise Box.Before) ∧
      Lanes n v rev s (t + 1) md ((ls.zip (O.profiles k (!rev) (ls.map (laneReq n cs.isEmpty))).val).map (laneNext n cs.isEmpty)) ∧
      ∀ is, is = ((ls.map (laneReq n cs.isEmpty)).zip (sweepGo O n s rev cs ((ls.zip (O.profiles k (!rev) (ls.map (laneReq n cs.isEmpty))).val).map (laneNext n cs.isEmpty))).val).map
          (fun t : Req × Alg.Path => (t.1, n - headD0 t.2.bd)) →
        (∀ i ∈ is, (ReqOK n i.1 ∧ i.1.box.x0 ≤ i.2 ∧ i.2 ≤ i.1.box.x1) ∧ Light n i.1.runs) ∧ (is.map fun i => i.1.box).Pairwise Box.Before := by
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
  have hq : List.Forall₂ (fun m q => V4.RowOK n v rev m ∧ V4.ReqAt n v rev t m q) md (ls.map (laneReq n cs.isEmpty)) :=
    V4.F₂.map hl fun m L h => ⟨h.1.1, V4.laneReq_at h.1.1 h.2 ht' hlast⟩
  have q1 : ∀ q ∈ ls.map (laneReq n cs.isEmpty), ReqOK n q ∧ Light n q.runs := fun q hq' => by
    obtain ⟨m, -, h1, h2⟩ := V4.F₂.mem hq q hq'
    exact ⟨h2.ok h1 ht', req_light (ReqAt.small F h2)⟩
  have q2 : ((ls.map (laneReq n cs.isEmpty)).map Req.box).Pairwise Box.Before :=
    List.pairwise_map.2 (V4.F₂.pairwise hq hd fun _ _ _ _ h1 h2 h => V4.ReqAt.before h ht' h1.2 h2.2)
  have g := G.profiles k u hu (!rev) (ls.map (laneReq n cs.isEmpty)) (fun q h => (q1 q h).1) q2
  have hn : Lanes n v rev s (t + 1) md ((ls.zip (O.profiles k (!rev) (ls.map (laneReq n cs.isEmpty))).val).map (laneNext n cs.isEmpty)) :=
    V4.F₂.map (V4.F₂.zip hl g) fun m L h => ⟨h.1.1, V4.laneNext_at h.1.1.1 h.1.2 ht' hlast Ku h.2.1⟩
  refine ⟨u, hu, hc2, ht', ⟨q1, q2⟩, hn, ?_⟩
  rintro _ rfl
  have hp := V4.sweepGo_ok G K s hd cs (t + 1) _ hc2 ht' hn
  have hi := V4.F₂.map (Q := fun m (i : Req × ℕ) => (V4.RowOK n v rev m ∧ V4.ReqAt n v rev t m i.1) ∧ i.1.box.x0 ≤ i.2 ∧ i.2 ≤ i.1.box.x1)
    (f := fun t : Req × Alg.Path => (t.1, n - headD0 t.2.bd)) (V4.F₂.both hq hp) fun m i h => ⟨h.1, V4.BackAt.start h.1.2 h.2⟩
  refine ⟨fun i hi' => ?_, List.pairwise_map.2 (V4.F₂.pairwise hi hd fun _ _ _ _ h1 h2 h => V4.ReqAt.before h ht' h1.1.2 h2.1.2)⟩
  obtain ⟨m, -, h1, h2⟩ := V4.F₂.mem hi i hi'
  exact ⟨⟨h1.2.ok h1.1 ht', h2⟩, req_light (ReqAt.small F h1.2)⟩

theorem sweepGo_safe (hB : Ample σ n c) (G : OpsGood n S O) (H : OpsSafe n c S O D) {C : Type} {b : Block C} (F : Frame n b v) {kids : List B} (K : V4.KidsAre n S v rev kids)
    {md : List Mid} (hd : md.Pairwise fun m m' => ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t) (hw : ∀ m ∈ md, Words.weighted n n m.ask.job ∧ m.ask.x ≤ n) {ls : List Lane}
    (hl : Lanes n v rev (b.selD rev) 0 md ls) (hc : (sweepGo O n (b.selD rev) rev kids ls).cost ≤ c) :
    sweepGo.Safe σ B O n (b.selD rev) rev kids ls D.join D.screen D.points D.profiles := by
  refine ⟨fun n' s' rev' cs ls => n' = n ∧ s' = b.selD rev ∧ rev' = rev ∧ (∃ t, cs = kids.drop t ∧ t ≤ v.k ∧ Lanes n v rev (b.selD rev) t md ls) ∧
    (sweepGo O n (b.selD rev) rev cs ls).cost ≤ c, ⟨rfl, rfl, rfl, ⟨0, rfl, Nat.zero_le _, hl⟩, hc⟩, ?_⟩
  clear hl hc
  rintro n' _ rev' cs ls ⟨rfl, rfl, rfl, ⟨t, hcs, ht, hl⟩, hc⟩
  rcases cs with _ | ⟨k, cs⟩
  · refine ⟨fun _ => traverseL_safe σ fun L hL => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨m, hm, -, h1⟩ := V4.F₂.mem hl L hL
      obtain ⟨w1, w2⟩ := hw m hm
      rw [← h1.ask] at w1 w2
      exact laneEnd_safe (frame_selGood F _) hB w1 w2 (LaneAt.small F h1)
    all_goals intro _ _ h; exact absurd h.symm (List.cons_ne_nil _ _)
  · obtain ⟨u, hu, hc2, ht2, ⟨q1, q2⟩, hn, hi⟩ := sweep_step G F K _ hd hcs hl
    simp only [sweepGo, cost_bind, cost_tick, val_mapL, V5.zipL_val] at hc
    refine ⟨fun h => absurd h (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k' cs' e <;> obtain ⟨rfl, rfl⟩ := List.cons.inj e
    · intros; exact mapL_safe σ fun _ _ => trivial
    · rintro _ rfl _ rfl
      exact H.profiles _ u hu _ _ (fun q h => (q1 q h).1) q2 (fun q h => (q1 q h).2) (by rw [val_mapL]; omega)
    · intros; exact mapL_safe σ fun _ _ => trivial
    · rintro _ rfl _ rfl _ rfl _ rfl _ rfl
      rw [V5.zipL_val]
      exact ⟨rfl, rfl, rfl, ⟨t + 1, hc2, ht2, hn⟩, by simp only [val_mapL]; omega⟩
    · intros; exact mapL_safe σ fun _ _ => trivial
    · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
      rw [V5.zipL_val, V5.zipL_val]
      obtain ⟨i1, i2⟩ := hi _ rfl
      exact H.points _ u hu _ _ (fun i h => (i1 i h).1) i2 (fun i h => (i1 i h).2) (by simp only [val_mapL]; omega)
    · intros; exact mapL_safe σ fun _ _ => trivial

/-- **The sweep of a node is safe** under its contract. -/
theorem nodeSweep_safe (hB : Ample σ n c) (G : OpsGood n S O) (H : OpsSafe n c S O D) {b : Node B} (N : NodeIs n S b v) {ms : List Mid} (h1 : V3.Legal n b v rev ms)
    (h2 : ∀ m ∈ ms, Light n m.ask.job.runs) (hc : (nodeSweep O n b rev ms).cost ≤ c) : nodeSweep.Safe σ B O n b rev ms D.join D.screen D.points D.profiles := by
  have F : Frame n b v := N.1
  refine ⟨fun _ _ => mapL_safe σ fun _ _ => trivial, ?_⟩
  rintro _ rfl _ rfl _ rfl
  have hR : ∀ m ∈ ms.reverse, V4.MidOK n v rev (b.selD rev) m := fun m hm => by
    obtain ⟨a1, a2, a3⟩ := h1.1 m (List.mem_reverse.1 hm)
    have R := V4.rowOK factsStmt F a1 a2 a3
    exact ⟨R, fun L hL => V4.laneEnd_at factsStmt jobStmt F a1 R hL⟩
  have hs : Lanes n v rev (b.selD rev) 0 ms.reverse (ms.reverse.map (laneStart n)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun m hm => ⟨hR m hm, V4.laneStart_at (hR m hm).1⟩)
  simp only [nodeSweep, cost_bind, cost_tick, val_mapL, V0.val_revL] at hc
  rw [val_mapL, V0.val_revL]
  exact sweepGo_safe hB G H F (V4.kidsAre kidsStmt N rev) (List.pairwise_reverse.2 h1.2)
    (fun m hm => ask_small' (h1.1 m (List.mem_reverse.1 hm)).1 (h2 m (List.mem_reverse.1 hm))) hs (by omega)

end RangeLIS.Machine
