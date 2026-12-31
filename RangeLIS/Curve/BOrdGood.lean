import RangeLIS.Curve.BOrd
import RangeLIS.Curve.BStatements

/-!
# B4, an ordinary term: one event, the direct reads and the raw screens at all dates

**Paper:** `lem:small`, `lem:small-lists`.

`ord_event`: an event on the span costs `≲ S` and gives the next version with its mask.
**`ord_good`**: `Ordi.Good`, the reads at every date and the screen between any two dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band sorted_band mem_band strip)
open RangeLIS.BelowHalf.Piece (Spot Turns Keep winOf winOf_holds winOf_covers winOf_pts rects rectOf rects_spec grew_of score_band)
open RangeLIS.BelowHalf.Store (Mask MaskGood maskGood)
open RangeLIS.BelowHalf.Meet (Mat)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PM : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ} {t : Term}

/-- The versions so far are fewer than half of `S`. -/
theorem Track.few {α : Type} {L : Log α} {ev : ℕ → ℕ} {cur : ℕ} {date : ℕ → ℕ} {ver : ℕ → α} (h : Track q.n L ev s₀ cur date ver) (hq : q.Good) (hl : evs ev s₀ cur ≤ q.quota) : L.size < q.S ∧ L.size < q.n := by
  have a := hq.quota_le.1; have b := hq.bins; have c := hq.quota_pos
  rw [h.size]; omega

/-- **An event on the span**, `≲ S`. -/
theorem ord_event (hK : Quick K V PL PS) (hM : MaskGood PM) (hG : Given q Z act s₀ now) {o : Ordi σs} (ht : q.spot.Takes o.t) (hl : q.d ≤ o.t.l ∧ o.t.w ≤ q.e) {cur : ℕ} (hc : cur < now) {date : ℕ → ℕ}
    {ver : ℕ → OrdVer σs} (h : OrdIs V q o Z act s₀ cur (PM.unit q.n 0) date ver) {a : Bool × Point} (ha : act cur = some a) (hs : o.t.Sees a.2.2) : let r := ordEventT K q (cur + 1) a.1 a.2 o
    r.val.t = o.t ∧ (∃ date ver, OrdIs V q r.val Z act s₀ (cur + 1) (PM.unit q.n 0) date ver) ∧ r.cost ≤ (ordPrice PS PM).1.unit q.n 0 * q.S := by
  have hq := hG.site
  have hc0 := h.track.le
  have tr := hG.story.at_ hc0 hc ha
  have Y := hG.story.holds hc0 hc.le
  have Y' := hG.story.holds (hc0.trans (Nat.le_succ _)) hc
  obtain ⟨f1, f2⟩ := h.track.few hq (hG.life o.t le_rfl hc0 hc.le)
  obtain ⟨a₀, a1, a2⟩ := h.state o.log.size le_rfl
  have e0 : band (Z cur) o.t.l o.t.w = band (Z (date o.log.size)) o.t.l o.t.w := by rw [h.quiet hG.story hc.le hc0 le_rfl, ← h.track.size]
  rw [← e0] at a2
  have hz : q.d < a.2.2 ∧ a.2.2 ≤ q.e := by have := hs.1; have := hs.2; omega
  have hh := hq.labels
  obtain ⟨-, b2, b3, b4, b5⟩ := (hK.shorts q.spot hq.spot.scale.1).2.2 _ (winOf o.t 0) _ a₀ (band (Z (cur + 1)) o.t.l o.t.w) a.2 a.1 a2 (a1.trans_lt f1) ((winOf_holds o.t 0 _).2 hs)
    ⟨by change -(q.n : ℤ) ≤ _; omega, by change _ ≤ (q.n : ℤ); omega⟩ (grew_of tr Y Y' hs)
  obtain ⟨c1, c2⟩ := cuts_of hM hq ht tr Y Y' b3
  obtain ⟨p1, -, ⟨p2, p3⟩, -⟩ := (Log.price₂.2 (OrdVer σs) q.n).2 o.log date ver h.track.is
  obtain ⟨-, -, r3⟩ := rects_spec (rectOf o.t a.2.2) ((K.shorts q.spot).event (ver o.log.size).st a.2 a.1).val.2.2 0
  simp only [ordEventT, val_bind, cost_bind, p2, val_pure, cost_pure]
  set r := (K.shorts q.spot).event (ver o.log.size).st a.2 a.1 with hr
  set rs := (rects (fun k b => return rectOf o.t a.2.2 k b) 0 r.val.2.2) with hrs
  set D := Mask.build q.n o.t.l o.t.h o.t.v o.t.w rs.val with hD
  set x : OrdVer σs := ⟨r.val.2.1, a.1, some D.val⟩ with hx
  have L1 := h.track.is.congr (ver' := fun i => if i ≤ o.log.size then ver i else x) (next_mono h.track) (fun i hi => if_pos hi) (fun i hi => if_pos hi)
  have new : nextDate o.log date (cur + 1) (o.log.size + 1) = cur + 1 := by unfold nextDate; rw [if_neg (by omega)]; omega
  have old : ∀ i ≤ o.log.size, nextDate o.log date (cur + 1) i = date i := fun i hi => if_pos hi
  obtain ⟨g1, -⟩ := (Log.price₂.2 (OrdVer σs) q.n).2 o.log _ _ L1
  obtain ⟨q1, q2, q3⟩ := g1 (cur + 1) x f2 new (if_neg (by omega))
  have T := h.track.push (evT_eq_one.2 ⟨a, ha, hs⟩) q2 q1
  refine ⟨trivial, ⟨_, _, T, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · change i ≤ (o.log.push (cur + 1) x).val.size at hi
    rw [q2] at hi
    beta_reduce
    rcases hi.lt_or_eq with h5 | rfl
    · rw [old i (by omega), if_pos (by omega)]; exact h.state i (by omega)
    · rw [new, if_neg (by omega)]; exact ⟨a₀ + 1, by omega, b2⟩
  · change i < (o.log.push (cur + 1) x).val.size at hi
    rw [q2] at hi
    beta_reduce
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h5 | rfl
    · rw [old i (by omega), old (i + 1) (by omega), if_pos (by omega)]; exact h.cuts i h5
    · rw [new, old _ le_rfl, if_neg (by omega)]; exact ⟨_, rfl, c1.congr e0⟩
  · have b4' : r.val.2.2.length ≤ PS.unit q.n 0 * q.S := b4
    have b5' : r.cost ≤ PS.unit q.n 0 * q.S := b5
    have S1 : 1 ≤ q.S := hq.spot.scale.1
    have u1 : PM.unit q.n 0 * (r.val.2.2.length + 1) ≤ PM.unit q.n 0 * ((PS.unit q.n 0 + 1) * q.S) := Nat.mul_le_mul_left _ (by nlinarith)
    have u2 := Nat.mul_le_mul_right q.S ((ordPrice PS PM).2 q.n).2.2.2
    have u3 : (Log.price₂.1).unit q.n 0 ≤ (Log.price₂.1).unit q.n 0 * q.S := Nat.le_mul_of_pos_right _ S1
    have u4 : PS.unit q.n 0 * q.S ≤ (PS.unit q.n 0 + 1) * (PS.unit q.n 0 + 1) * q.S := Nat.mul_le_mul_right _ (by nlinarith)
    have e1 : ((PS.unit q.n 0 + 1 + PM.unit q.n 0) * (PS.unit q.n 0 + 1) + 2 * (Log.price₂.1).unit q.n 0 + 2) * q.S =
        (PS.unit q.n 0 + 1) * (PS.unit q.n 0 + 1) * q.S + PM.unit q.n 0 * ((PS.unit q.n 0 + 1) * q.S) + 2 * ((Log.price₂.1).unit q.n 0 * q.S) + 2 * q.S := by ring
    have e2 : (PS.unit q.n 0 + 1) * (PS.unit q.n 0 + 1) * q.S = PS.unit q.n 0 * (PS.unit q.n 0 * q.S) + 2 * (PS.unit q.n 0 * q.S) + q.S := by ring
    omega

/-! ### The masks between two dates -/

/-- The sign of a list that is undone. -/
def turned (turn : Bool) (x : ℤ) : ℤ := if turn then -x else x

theorem sign_xor (turn up : Bool) : BelowHalf.Dual.sign (xor turn up) = turned turn (BelowHalf.Dual.sign up) := by cases turn <;> cases up <;> rfl

/-- **The masks of the events `i+1 … i+k`** add up to the change of the scores. -/
theorem patches_spec {o : Ordi σs} {κ cur : ℕ} {date : ℕ → ℕ} {ver : ℕ → OrdVer σs} (h : OrdIs V q o Z act s₀ cur κ date ver) (turn : Bool) : ∀ k i, i + k ≤ o.log.size →
    let r := patchesOfT turn ((List.range' (i + 1) k).map ver)
    r.val.length = k ∧ (∀ p ∈ r.val, p.Good o.t.v o.t.w κ) ∧ r.cost = k + 1 ∧
      ∀ x j, (boxOf o.t).Has x j → sumOf r.val x j = turned turn (onF (fun x j => x ≤ j) (fun x j => Story.T q Z (date (i + k)) x j - Story.T q Z (date i) x j) x j)
  | 0, i, _ => by
    refine ⟨rfl, fun p hp => by simp [patchesOfT] at hp, rfl, fun x j _ => ?_⟩
    simp [patchesOfT, sumOf, onF, turned]
  | k + 1, i, hi => by
    obtain ⟨a1, a2, a3, a4⟩ := patches_spec h turn k (i + 1) (by omega)
    obtain ⟨D, d1, d2⟩ := h.cuts i (by omega)
    have e : i + 1 + k = i + (k + 1) := by omega
    rw [e] at a4
    simp only [List.range'_succ, List.map_cons, patchesOfT, val_bind, cost_bind, cost_tick, d1, val_pure, cost_pure]
    refine ⟨by rw [List.length_cons, a1], fun p hp => ?_, by rw [a3]; omega, fun x j hx => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact d2.good turn
      · exact a2 p hp
    · have c := d2.value x j hx
      have s := a4 x j hx
      have u : sumOf (cutPatch turn (ver (i + 1)).up D :: (patchesOfT turn ((List.range' (i + 1 + 1) k).map ver)).val) x j =
          turned turn (if ((cutPatch false (ver (i + 1)).up D).lo j).val ≤ x ∧ x ≤ ((cutPatch false (ver (i + 1)).up D).hi j).val then BelowHalf.Dual.sign (ver (i + 1)).up else 0) +
            sumOf (patchesOfT turn ((List.range' (i + 1 + 1) k).map ver)).val x j := by
        simp only [sumOf, List.map_cons, List.sum_cons]
        congr 1
        change (if ((cutPatch false (ver (i + 1)).up D).lo j).val ≤ x ∧ x ≤ ((cutPatch false (ver (i + 1)).up D).hi j).val then BelowHalf.Dual.sign (xor turn (ver (i + 1)).up) else 0) = _
        split_ifs
        · exact sign_xor _ _
        · cases turn <;> simp [turned]
      rw [u, ← c, s]
      unfold onF turned Story.T
      split_ifs <;> ring

/-- A screen is right for any matrix with the same values, and with larger numbers. -/
theorem good_mono {Q : Screen} {S : BelowHalf.Meet.Shape} {D D' : Mat} {κ φ ρ κ' φ' ρ' : ℕ} (h : Q.Good S D κ φ ρ) (e : ∀ x j, S.Feas x j → D' x j = D x j) (h1 : κ ≤ κ') (h2 : φ ≤ φ') (h3 : ρ ≤ ρ') : Q.Good S D' κ' φ' ρ' :=
  ⟨fun L hL o => let ⟨a, b⟩ := h.points L hL o
      ⟨a.trans (List.map_congr_left fun x hx => (e _ _ (hL x hx)).symm), b.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩,
    fun L hL o => let ⟨a, b, c⟩ := h.test L hL o
      ⟨(List.forall₂_iff_get.2 ⟨a.length_eq, fun i hi hi' d hd p j hp => by
          rw [e p j ((hL _ (List.getElem_mem hi)).2 p j hp)]; exact (List.forall₂_iff_get.1 a).2 i hi hi' d hd p j hp⟩), b.trans h2, c.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩⟩

/-! ### All dates -/

/-- The price of the direct work on an ordinary term. -/
def ordPrice₂ (PS PM : Price) : {P : Price // ∀ n, PS.unit n 0 + (Log.price₂.1).unit n 0 ≤ P.unit n 0 ∧
    (Log.price₂.1).unit n 0 + 2 + (8 * (PM.unit n 0 + 2) + 8) ≤ P.unit n 0 ∧ (Log.price₂.1).unit n 0 + 2 + 8 * (PM.unit n 0 + 2) * (lg n + 3) ≤ P.unit n 0} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => PS.unit n 0 + (Log.price₂.1).unit n 0 + (2 + (8 * (PM.unit n 0 + 2) + 8)) + 8 * (PM.unit n 0 + 2) * (lg n + 3) := by cheap
  exact ⟨Q, fun n => by have := hQ n 0; beta_reduce at this; exact ⟨by omega, by omega, by omega⟩⟩

theorem ord_good (hK : Quick K V PL PS) (hG : Given q Z act s₀ now) {o : Ordi σs} {cur : ℕ} (hc : cur ≤ now) {date : ℕ → ℕ} {ver : ℕ → OrdVer σs}
    (h : OrdIs V q o Z act s₀ cur (PM.unit q.n 0) date ver) {u : ℕ} (hu : (ordPrice₂ PS PM).1.unit q.n 0 ≤ u) : o.Good K q Z act s₀ cur u := by
  have hq := hG.site
  have hc0 := h.track.le
  obtain ⟨w1, w2, w3⟩ := (ordPrice₂ PS PM).2 q.n
  obtain ⟨-, -, -, fd, bt⟩ := (Log.price₂.2 (OrdVer σs) q.n).2 o.log date ver h.track.is
  have num : ∀ s, s₀ ≤ s → s ≤ cur → (o.log.find s).val = evs (evT o.t act) s₀ s := fun s h1 h2 => (fd s (h.track.zero.trans_le h1)).1.2.trans (h.track.find h1 h2)
  have le : ∀ s, s₀ ≤ s → s ≤ cur → evs (evT o.t act) s₀ s ≤ o.log.size := fun s h1 h2 => h.track.size ▸ evs_mono _ h1 h2
  refine ⟨fun s h1 h2 x j hx => ?_, fun v s h1 h2 h3 h4 => ?_⟩
  · obtain ⟨-, -, a3, a4⟩ := fd s (h.track.zero.trans_le h1)
    rw [num s h1 h2] at a3
    obtain ⟨a, -, a2⟩ := h.state _ (le s h1 h2)
    rw [← h.quiet hG.story hc h1 h2] at a2
    obtain ⟨c1, c2⟩ := (hK.shorts q.spot hq.spot.scale.1).1 _ _ _ a a2 x j hx.2.2.2.2 ((winOf_covers o.t 0 x j).2 ⟨hx.1, hx.2.2.2.1⟩)
    simp only [Ordi.readT, val_bind, cost_bind, a3]
    refine ⟨c1.trans (score_band (p := (q.a, x)) (r := (q.b, j)) hx.1 hx.2.2.2.1), ?_⟩
    have c2' : ((K.shorts q.spot).read (ver (evs (evT o.t act) s₀ s)).st x j).cost ≤ PS.unit q.n 0 := c2
    omega
  · set a := min v s with ha
    set b := max v s with hb
    have a0 : s₀ ≤ a := le_min h1 h3
    have ab : a ≤ b := min_le_max
    have b1 : b ≤ cur := max_le h2 h4
    obtain ⟨g1, g2⟩ := bt a b (h.track.zero.trans_le a0) ab
    rw [num a a0 (ab.trans b1), num b (a0.trans ab) b1] at g1 g2
    have cnt := evs_add (evT o.t act) a0 ab
    set i := evs (evT o.t act) s₀ a with hi
    set c := evs (evT o.t act) a b with hc'
    have e1 : evs (evT o.t act) s₀ b - i = c := by omega
    rw [e1] at g1 g2
    have ic : i + c ≤ o.log.size := by rw [cnt]; exact le b (a0.trans ab) b1
    obtain ⟨p1, p2, p3, p4⟩ := patches_spec h (decide (s < v)) c i ic
    set ps := (patchesOfT (decide (s < v)) ((List.range' (i + 1) c).map ver)).val with hps
    have pv : (o.patchesT v s).val = ps := by simp only [Ordi.patchesT, val_bind]; rw [← ha, ← hb, g1]
    have pc : (o.patchesT v s).cost ≤ (Log.price₂.1).unit q.n 0 * (c + 1) + (c + 1) := by simp only [Ordi.patchesT, cost_bind]; rw [← ha, ← hb, g1, p3]; omega
    have sm : c ≤ 2 ^ lg q.n := by
      have x1 : c ≤ q.quota := hG.life o.t a0 ab (b1.trans hc)
      have x2 := hq.quota_le.1; have x3 := hq.bins.2.2
      have x4 := Nat.lt_pow_succ_log_self (b := 2) (by decide) (q.n + 2)
      change c ≤ 2 ^ (Nat.log 2 (q.n + 2) + 1)
      rw [Nat.succ_eq_add_one] at x4; omega
    have G := maskScreen_good (r₀ := o.t.l) (r₁ := o.t.h) (c₀ := o.t.v) (c₁ := o.t.w) (g := lg q.n) p2 (by rw [p1]; exact sm)
    rw [p1] at G
    have val : ∀ x j, (boxOf o.t).Has x j → sumOf ps x j = onF (fun x j => x ≤ j) (fun x j => Story.T q Z s x j - Story.T q Z v x j) x j := fun x j hx => by
      rw [p4 x j hx, cnt]
      have t1 : ∀ d, s₀ ≤ d → d ≤ cur → Story.T q Z (date (evs (evT o.t act) s₀ d)) x j = Story.T q Z d x j := fun d d1 d2 => by
        obtain ⟨k1, k2, k3, -⟩ := h.track.quiet d1 d2
        exact (hG.story.trans_quiet k1 k2 (d2.trans hc) k3 hx.1.1 hx.2.2).symm
      unfold onF
      beta_reduce
      rw [t1 a a0 (ab.trans b1), t1 b (a0.trans ab) b1]
      by_cases hsv : s < v
      · rw [show a = s from min_eq_right hsv.le, show b = v from max_eq_left hsv.le, decide_eq_true hsv]
        split_ifs <;> simp [turned]
      · rw [show a = v from min_eq_left (not_lt.1 hsv), show b = s from max_eq_right (not_lt.1 hsv), decide_eq_false hsv]
        split_ifs <;> simp [turned]
    have cost : ∀ m : ℕ, (o.patchesT v s).cost + ((8 * (PM.unit q.n 0 + 2) + 8) * (m + 1) + 8 * (PM.unit q.n 0 + 2) * (c * (lg q.n + 3))) ≤ u * (m + 1) + u * c := fun m => by
      have x1 := Nat.mul_le_mul_right (m + 1) (w2.trans hu)
      have x2 := Nat.mul_le_mul_right c (w3.trans hu)
      have e2 : 8 * (PM.unit q.n 0 + 2) * (c * (lg q.n + 3)) = 8 * (PM.unit q.n 0 + 2) * (lg q.n + 3) * c := by ring
      rw [Nat.add_mul] at x1 x2
      rw [e2]
      have e3 : (Log.price₂.1).unit q.n 0 + 2 ≤ ((Log.price₂.1).unit q.n 0 + 2) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have e4 : (Log.price₂.1).unit q.n 0 * (c + 1) + (c + 1) + 1 + c = ((Log.price₂.1).unit q.n 0 + 2) * c + ((Log.price₂.1).unit q.n 0 + 2) := by ring
      omega
    refine ⟨fun L hL ho => ?_, fun L hL ho => ?_⟩
    · obtain ⟨m1, m2⟩ := G.points L hL ho
      simp only [Ordi.screen, val_bind, cost_bind]
      rw [pv]
      exact ⟨m1.trans (List.map_congr_left fun x hx => val _ _ (feas_full.1 (hL x hx))), le_trans (by omega) (cost L.length)⟩
    · obtain ⟨m1, m2, m3⟩ := G.test L hL ho
      simp only [Ordi.screen, val_bind, cost_bind]
      rw [pv]
      exact ⟨List.forall₂_iff_get.2 ⟨m1.length_eq, fun i hi hi' d hd p j hp => by
        rw [← val p j (feas_full.1 ((hL _ (List.getElem_mem hi)).2 p j hp))]; exact (List.forall₂_iff_get.1 m1).2 i hi hi' d hd p j hp⟩, m2, le_trans (by omega) (cost L.length)⟩

end RangeLIS.Curve.Little
