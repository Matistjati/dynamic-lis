module

public import RangeLIS.Corridor.ValSweepBack

/-!
# `SweepStmt`

`sweepGo_ok`: the sweep from child `t` on, by induction on the remaining children. `nodeSweep_good`, `oldGo_ok`, `nodeOld_good`, and the statement.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace V4

variable {B : Type} {n : ℕ} {S : B → View → Prop} {O : Ops B} {v : View} {rev : Bool}

/-- A midpoint with everything the sweep needs, also at the last boundary. -/
def MidOK (n : ℕ) (v : View) (rev : Bool) (s : Split) (m : Mid) : Prop :=
  RowOK n v rev m ∧ ∀ L, LaneAt n v rev v.k m L → BackAt n v rev v.k m (laneEnd n s L).val

/-- The children, as `KidsStmt` gives them. -/
def KidsAre (n : ℕ) (S : B → View → Prop) (v : View) (rev : Bool) (kids : List B) : Prop :=
  kids.length = v.k ∧ ∀ t (h : t < kids.length), ∃ u, S kids[t] u ∧ KidOK n v rev t u

theorem kidsAre (h1 : KidsStmt) {b : Node B} (N : NodeIs n S b v) (rev : Bool) : KidsAre n S v rev (kidsD b rev).val := by
  obtain ⟨k1, k2⟩ := h1 B n S b v N rev
  refine ⟨k1, fun t h => ?_⟩
  obtain ⟨u, u1, -, -, u4⟩ := k2 t h
  exact ⟨u, u1, u4⟩

/-- **The sweep** from child `t` on. `md`: the midpoints, in descending order. -/
theorem sweepGo_ok (G : OpsGood n S O) {kids : List B} (K : KidsAre n S v rev kids) (s : Split) {md : List Mid}
    (hd : md.Pairwise fun m m' => ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t) :
    ∀ (cs : List B) (t : ℕ) (ls : List Lane), cs = kids.drop t → t ≤ v.k →
      List.Forall₂ (fun m L => MidOK n v rev s m ∧ LaneAt n v rev t m L) md ls →
      List.Forall₂ (BackAt n v rev t) md (sweepGo O n s rev cs ls).val := by
  intro cs
  induction cs with
  | nil =>
    intro t ls hc ht hl
    have h1 : kids.length ≤ t := List.drop_eq_nil_iff.1 hc.symm
    have h2 : t = v.k := by have := K.1; omega
    subst h2
    simp only [sweepGo, val_bind, val_traverseL]
    exact F₂.map hl fun m L h => h.1.2 L h.2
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
    have hq : List.Forall₂ (fun m q => RowOK n v rev m ∧ ReqAt n v rev t m q) md (ls.map (laneReq n cs.isEmpty)) :=
      F₂.map hl fun m L h => ⟨h.1.1, laneReq_at h.1.1 h.2 ht' hlast⟩
    have g := G.profiles c u hu (!rev) (ls.map (laneReq n cs.isEmpty))
      (fun q hq' => by obtain ⟨m, -, h1, h2⟩ := F₂.mem hq q hq'; exact h2.ok h1 ht')
      (List.pairwise_map.2 (F₂.pairwise hq hd fun _ _ _ _ h1 h2 h => ReqAt.before h ht' h1.2 h2.2))
    have hn := F₂.map (Q := fun m L => MidOK n v rev s m ∧ LaneAt n v rev (t + 1) m L) (f := laneNext n cs.isEmpty) (F₂.zip hl g)
      fun m L h => ⟨h.1.1, laneNext_at h.1.1.1 h.1.2 ht' hlast Ku h.2.1⟩
    have hp := ih (t + 1) _ hc2 ht' hn
    have hi := F₂.map (Q := fun m (i : Req × ℕ) => (RowOK n v rev m ∧ ReqAt n v rev t m i.1) ∧ i.1.box.x0 ≤ i.2 ∧ i.2 ≤ i.1.box.x1)
      (f := fun t : Req × Path => (t.1, n - headD0 t.2.bd)) (F₂.both hq hp) fun m i h => ⟨h.1, BackAt.start h.1.2 h.2⟩
    have k := G.points c u hu (!rev) _
      (fun i hi' => by obtain ⟨m, -, h1, h2⟩ := F₂.mem hi i hi'; exact ⟨h1.2.ok h1.1 ht', h2⟩)
      (List.pairwise_map.2 (F₂.pairwise hi hd fun _ _ _ _ h1 h2 h => ReqAt.before h ht' h1.1.2 h2.1.2))
    have r := F₂.back (Z := BackAt n v rev t) (w := fun t : Path × (ℤ × ℕ) => (⟨t.1.score, (n - t.2.2) :: t.1.bd⟩ : Path)) hq hp k
      fun m q p r h1 h2 h3 => BackAt.cons h1.1 ht' Ku h1.2 h2 h3
    simpa only [sweepGo, val_bind, val_mapL, zipL_val] using r

/-- A path from the first boundary on is the canonical path. -/
theorem BackAt.isNow (h0 : FactsStmt) {C : Type} {b : Block C} (F : Frame n b v) {m : Mid} (R : RowOK n v rev m) {p : Path}
    (h : BackAt n v rev 0 m p) : IsNow n v rev m.ask p := by
  obtain ⟨-, -, -, ⟨hPk, -⟩, -⟩ := h0 C n b v F rev
  have h1 := h.mem
  rw [R.first.1, R.first.2] at h1
  refine ⟨h.len, ⟨le_antisymm h1.2 h1.1, ?_, fun t t1 t2 => ?_⟩, h.score⟩
  · rw [hPk]; exact h.last v.k (Nat.zero_add _)
  · have := h.back t (by omega) (by omega)
    rw [Nat.zero_add] at this
    exact this

theorem nodeSweep_good (h0 : FactsStmt) (h1 : KidsStmt) (h2 : JobStmt) (G : OpsGood n S O) :
    SweepGood n (NodeIs n S) (nodeSweep O n) := by
  intro b v N rev ms hms hd
  have F : Frame n b v := N.1
  have hR : ∀ m ∈ ms.reverse, MidOK n v rev (b.selD rev) m := fun m hm => by
    obtain ⟨a1, a2, a3⟩ := hms m (List.mem_reverse.1 hm)
    have R := rowOK h0 F a1 a2 a3
    exact ⟨R, fun L hL => laneEnd_at h0 h2 F a1 R hL⟩
  have hs : List.Forall₂ (fun m L => MidOK n v rev (b.selD rev) m ∧ LaneAt n v rev 0 m L) ms.reverse
      (ms.reverse.map (laneStart n)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun m hm => ⟨hR m hm, laneStart_at (hR m hm).1⟩)
  have r := sweepGo_ok G (kidsAre h1 N rev) (b.selD rev) (List.pairwise_reverse.2 hd) _ 0 _ rfl (Nat.zero_le _) hs
  have r' : List.Forall₂ (fun m p => IsNow n v rev m.ask p) ms.reverse
      (sweepGo O n (b.selD rev) rev (kidsD b rev).val (ms.reverse.map (laneStart n))).val := by
    refine ((List.forall₂_and_left _ _).2 ⟨hR, r⟩).imp fun m p h => ?_
    exact BackAt.isNow h0 F h.1.1 h.2
  have r'' := List.forall₂_reverse_iff.2 r'
  rw [List.reverse_reverse] at r''
  simpa only [nodeSweep, val_bind, val_mapL, V0.val_revL] using r''

/-! ### The snapshot path -/

/-- The boundaries `t, …, k` of a snapshot path from `x` to `z`. -/
structure OldAt (n : ℕ) (v : View) (rev : Bool) (x z t : ℕ) (r : List ℕ) : Prop where
  len : r.length + t = v.k + 1
  mem : x ≤ bdF r 0 ∧ bdF r 0 ≤ n
  last : ∀ j, t + j = v.k → bdF r j = z
  back : ∀ j, t + j < v.k → IsGreatest (fun s => v.P₀ n rev (t + j) x s + v.A₀ n rev (t + j) s (bdF r (j + 1))) x (bdF r (j + 1))
    (bdF r j)

theorem oldGo_ok (G : OpsGood n S O) {kids : List B} (K : KidsAre n S v rev kids) {x z : ℕ} (hxz : x ≤ z) (hz : z ≤ n) :
    ∀ (cs : List B) (t : ℕ), cs = kids.drop t → t ≤ v.k → OldAt n v rev x z t (oldGo O n rev x z cs).val := by
  intro cs
  induction cs with
  | nil =>
    intro t hc ht
    have h1 : kids.length ≤ t := List.drop_eq_nil_iff.1 hc.symm
    have h2 : t = v.k := by have := K.1; omega
    subst h2
    refine ⟨Nat.add_comm _ _, ⟨hxz, hz⟩, fun j hj => ?_, fun j hj => by omega⟩
    have : j = 0 := by omega
    subst this; rfl
  | cons c cs ih =>
    intro t hc ht
    have htk : t < kids.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (not_lt.1 h)] at hc
      exact List.cons_ne_nil _ _ hc
    have ht' : t < v.k := K.1 ▸ htk
    rw [List.drop_eq_getElem_cons htk] at hc
    obtain ⟨hc1, hc2⟩ := List.cons.inj hc
    obtain ⟨u, hu, Ku⟩ := K.2 t htk
    rw [← hc1] at hu
    have I := ih (t + 1) hc2 ht'
    simp only [oldGo, val_bind, val_pure]
    generalize (oldGo O n rev x z cs).val = r at I ⊢
    obtain ⟨i1, i2⟩ := I.mem
    rw [headD0_eq]
    have g := G.join c u hu (!rev) (n - bdF r 0) (n - x) (n - bdF r 0) (n - x) (by omega)
    generalize (O.join c (!rev) (n - bdF r 0) (n - x) (n - bdF r 0) (n - x)).val = p at g ⊢
    have g1 := g.1
    rw [max_self, min_self] at g1
    have g2 := isGreatest_refl (g := fun s => v.P₀ n rev t x s + v.A₀ n rev t s (bdF r 0)) i1 i2 g1 fun s s1 s2 => by
      rw [(Ku s (bdF r 0) (by omega) i2).2.1, (Ku x s (by omega) (by omega)).2.2]; ring
    refine ⟨?_, ⟨g2.1.1, g2.1.2.trans i2⟩, fun j hj => ?_, fun j hj => ?_⟩
    · have := I.len
      simp only [List.length_cons]; omega
    · rcases j with _ | j
      · omega
      · exact I.last j (by omega)
    · rcases j with _ | j
      · exact g2
      · have := I.back j (by omega)
        have e : t + 1 + j = t + (j + 1) := by omega
        rw [e] at this
        exact this

theorem nodeOld_val (b : Node B) (rev : Bool) (a : Ask) : (nodeOld O n b rev a).val =
    ⟨(a.job.top (b.selD rev) a.x).val.1,
      a.x :: (oldGo O n rev a.x (a.job.top (b.selD rev) a.x).val.2 ((kidsD b rev).val.drop 1)).val⟩ := by
  simp only [nodeOld, val_bind, val_pure]
  cases (kidsD b rev).val <;> rfl

theorem nodeOld_good (h0 : FactsStmt) (h1 : KidsStmt) (h2 : JobStmt) (G : OpsGood n S O) :
    OldGood n (NodeIs n S) (nodeOld O n) := by
  intro b v N rev a ha
  have F : Frame n b v := N.1
  have K := kidsAre h1 N rev
  obtain ⟨hk, -, -, ⟨-, hPk₀⟩, -, ⟨hu, hw⟩, -⟩ := h0 _ n b v F rev
  have J := (h2 n (dirW n rev v.old) (v.next n rev) a.job.toReq hu hw ha.1).2.2.1
  rw [← F.sel rev, ← ha.2.2.2] at J
  have P := J a.x ha.2.1 ha.2.2.1
  rw [nodeOld_val]
  generalize (a.job.top (b.selD rev) a.x).val = p at P ⊢
  obtain ⟨P1, P2⟩ := P
  have hxp : a.x ≤ p.2 := (le_max_left _ _).trans P1.1.1
  have hpn : p.2 ≤ n := P1.1.2.trans (ha.1.2.1.trans ha.1.2.2.1)
  have I := oldGo_ok G K hxp hpn _ 1 rfl hk
  generalize (oldGo O n rev a.x p.2 ((kidsD b rev).val.drop 1)).val = r at I ⊢
  refine ⟨?_, ⟨rfl, ?_, fun t t1 t2 => ?_⟩, ?_⟩
  · have := I.len
    simp only [List.length_cons]; omega
  · obtain ⟨j, hj⟩ : ∃ j, v.k = j + 1 := ⟨v.k - 1, by omega⟩
    have e : bdF (a.x :: r) v.k = p.2 := by rw [hj]; exact I.last j (by omega)
    simp only [e, hPk₀]
    exact P1
  · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
    have := I.back j (by omega)
    rw [Nat.add_comm 1 j] at this
    exact this
  · simp only [P2]
    exact P1.opt_eq.symm

end V4

open V4

/-- **`SweepStmt`.** -/
theorem sweepStmt (h0 : FactsStmt) (h1 : KidsStmt) (h2 : JobStmt) : SweepStmt := fun _ _ _ _ G =>
  ⟨nodeSweep_good h0 h1 h2 G, nodeOld_good h0 h1 h2 G⟩

end RangeLIS.Corridor.Alg
