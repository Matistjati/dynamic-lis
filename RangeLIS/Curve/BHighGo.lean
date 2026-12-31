import RangeLIS.Curve.BHighLife

/-!
# B4, a high cell: one event on its span

**Paper:** `lem:small`, `lem:small-lists`.

**`high_event`**: the state `HighIs` stays true, `≲ S`.
**`high_state`**: the same words for the program `highEventT`, run along the dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Turns Keep)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PE PF PR : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ} {t : Term}

/-- **All layers of a cell at one event.** -/
theorem lays_event (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hR : RectGood PR) (hq : q.Good) (ht : q.spot.Takes t) {z : Point} (hs : t.Sees z.2) {Z₀ Y Y' : List Point} {k a κ : ℕ} {up : Bool} (hm : (band Z₀ t.l t.w).length ≤ 2 * q.S ^ 2)
    (h : Turns up z Y Y') (hY : q.spot.Holds Y) (hY' : q.spot.Holds Y') (ha : a < q.S) : ∀ (B : List Lay) (W : List (LayVer σl)), (∀ l ∈ B, LayIs q t Z₀ k l κ) → List.Forall₂ (fun l v => VerIs K V q t k l Y a v) B W →
    let r := laysEventT K q t up z B W
    List.Forall₂ (fun l v => VerIs K V q t k l Y' (a + 1) v) B r.val ∧ List.Forall₂ (fun l v => StepIs q t l Y Y' up z v ((stepPrice PL PE PR).1.unit q.n 0)) B r.val ∧
      r.cost ≤ B.length * ((stepPrice PL PE PR).1.unit q.n 0 * (8 * (q.M + 1) * q.S) + 1) + 1
  | [], _, _, .nil => ⟨.nil, .nil, by simp [laysEventT]⟩
  | l :: B, v :: W, hl, .cons hv hW => by
    obtain ⟨a1, a2, a3⟩ := lay_event hK hE hR hq ht hs (hl l List.mem_cons_self) hm h hY hY' hv ha
    obtain ⟨b1, b2, b3⟩ := lays_event hK hE hR hq ht hs hm h hY hY' ha B W (fun l h => hl l (List.mem_cons_of_mem _ h)) hW
    refine ⟨.cons a1 b1, .cons a2 b2, ?_⟩
    simp only [laysEventT, cost_bind, cost_tick, cost_pure, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The points of a term at the birth. -/
theorem Given.scale (hG : Given q Z act s₀ now) (t : Term) : (band (Z s₀) t.l t.w).length ≤ 2 * q.S ^ 2 := by
  have h1 := hG.lasts.small
  have h2 : (band (Z s₀) t.l t.w).length ≤ (Z s₀).length := List.length_filter_le _ _
  have h3 := hG.site.quota_le.1
  have h4 : q.S ≤ q.S ^ 2 := Nat.le_self_pow (by decide) _
  omega

/-- **An event on the span of a high cell**, `≲ S`. -/
theorem high_event (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (PF : Price) (hR : RectGood PR) (hG : Given q Z act s₀ now) {c : High σl} (ht : q.spot.Takes c.t) {cur : ℕ} (hc : cur < now) {k : ℕ} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)}
    (h : HighIs K V q c Z act s₀ cur k ((highPrice PL PE PF PR).1.unit q.n 0) date ver) {a : Bool × Point} (ha : act cur = some a) (hs : c.t.Sees a.2.2) : let r := highEventT K q (cur + 1) a.1 a.2 c
    (r.val.t = c.t ∧ r.val.lays = c.lays) ∧ (∃ date ver, HighIs K V q r.val Z act s₀ (cur + 1) k ((highPrice PL PE PF PR).1.unit q.n 0) date ver) ∧ r.cost ≤ q.unit (highPrice PL PE PF PR).1 1 * q.S := by
  have hq := hG.site
  have hc0 := h.track.le
  have tr := hG.story.at_ hc0 hc ha
  have Y := hG.story.holds hc0 hc.le
  have Y' := hG.story.holds (hc0.trans (Nat.le_succ _)) hc
  obtain ⟨f1, f2⟩ := h.track.few hq (hG.life c.t le_rfl hc0 hc.le)
  obtain ⟨-, p2, p3⟩ := (highPrice PL PE PF PR).2 q.n
  have e0 : band (Z cur) c.t.l c.t.w = band (Z (date c.log.size)) c.t.l c.t.w := by rw [h.quiet hG.story hc.le hc0 le_rfl, ← h.track.size]
  have old' : List.Forall₂ (fun l v => VerIs K V q c.t k l (Z cur) c.log.size v) c.lays (ver c.log.size) :=
    (h.state c.log.size le_rfl).imp fun l v hv => ⟨by rw [e0]; exact hv.legs, hv.trees⟩
  obtain ⟨g1, g2, g3⟩ := lays_event hK hE hR hq ht hs (hG.scale c.t) tr Y Y' f1 c.lays (ver c.log.size) h.lays old'
  obtain ⟨-, -, ⟨t2, t3⟩, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log date ver h.track.is
  have v : (highEventT K q (cur + 1) a.1 a.2 c).val = ⟨c.t, c.arr, (c.log.push (cur + 1) (laysEventT K q c.t a.1 a.2 c.lays (ver c.log.size)).val).val⟩ := by
    simp only [highEventT, val_bind, t2, val_pure]
  have w : (highEventT K q (cur + 1) a.1 a.2 c).cost = c.log.top.cost + ((laysEventT K q c.t a.1 a.2 c.lays (ver c.log.size)).cost + ((c.log.push (cur + 1) (laysEventT K q c.t a.1 a.2 c.lays (ver c.log.size)).val).cost + 0)) := by
    simp only [highEventT, cost_bind, t2, cost_pure]
  set x := (laysEventT K q c.t a.1 a.2 c.lays (ver c.log.size)) with hx
  have L1 := h.track.is.congr (ver' := fun i => if i ≤ c.log.size then ver i else x.val) (next_mono h.track) (fun i hi => if_pos hi) (fun i hi => if_pos hi)
  have new : nextDate c.log date (cur + 1) (c.log.size + 1) = cur + 1 := by unfold nextDate; rw [if_neg (by omega)]; omega
  have old : ∀ i ≤ c.log.size, nextDate c.log date (cur + 1) i = date i := fun i hi => if_pos hi
  obtain ⟨r1, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log _ _ L1
  obtain ⟨q1, q2, q3⟩ := r1 (cur + 1) x.val f2 new (if_neg (by omega))
  have T := h.track.push (evT_eq_one.2 ⟨a, ha, hs⟩) q2 q1
  dsimp only
  rw [v, w]
  refine ⟨⟨rfl, rfl⟩, ⟨_, _, T, h.lays, h.count, h.draws, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · change i ≤ (c.log.push (cur + 1) x.val).val.size at hi
    rw [q2] at hi
    beta_reduce
    rcases hi.lt_or_eq with h5 | rfl
    · rw [old i (by omega), if_pos (by omega)]; exact h.state i (by omega)
    · rw [new, if_neg (by omega)]; exact g1
  · change i < (c.log.push (cur + 1) x.val).val.size at hi
    rw [q2] at hi
    beta_reduce
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h5 | rfl
    · rw [old i (by omega), old (i + 1) (by omega), if_pos (by omega)]; exact h.move i h5
    · rw [new, old _ le_rfl, if_neg (by omega)]
      exact ⟨cur, a, ⟨rfl, hc0⟩, ⟨ha, hs⟩, e0, g2.imp fun l v hv => hv.mono (by omega)⟩
  · have S1 : 1 ≤ q.S := hq.spot.scale.1
    have M1 := hq.bins.1
    have x9 : q.unit (highPrice PL PE PF PR).1 1 * q.S = (highPrice PL PE PF PR).1.unit q.n 0 * (q.M * (q.ws.length + 1) * q.S) := by unfold Site.unit; rw [pow_one]; ring
    rw [x9]
    rw [h.count] at g3
    generalize hb : (stepPrice PL PE PR).1.unit q.n 0 = b at *
    generalize hg : (Log.price₂.1).unit q.n 0 = g at *
    have x4 : q.ws.length * (b * (8 * (q.M + 1) * q.S) + 1) ≤ 16 * (b * (q.M * (q.ws.length + 1) * q.S)) + q.ws.length := by
      have : b * (8 * (q.M + 1) * q.S) ≤ b * (16 * q.M * q.S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      calc _ ≤ q.ws.length * (b * (16 * q.M * q.S) + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 16 * (b * (q.M * q.ws.length * q.S)) + q.ws.length := by ring
        _ ≤ _ := by gcongr; omega
    have x2 : q.ws.length + 1 ≤ q.M * (q.ws.length + 1) * q.S := (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ S1)
    generalize hA : q.M * (q.ws.length + 1) * q.S = A at *
    have x6 : g ≤ g * A := Nat.le_mul_of_pos_right _ (by omega)
    have x7 := Nat.mul_le_mul_right A p2
    have x8 : (2 * g + 16 * b + 2) * A = 2 * (g * A) + 16 * (b * A) + 2 * A := by ring
    omega

end RangeLIS.Curve.Little
