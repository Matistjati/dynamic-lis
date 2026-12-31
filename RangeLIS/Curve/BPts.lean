import RangeLIS.Curve.BKitDefs
import RangeLIS.Curve.BLittle

/-!
# B4 as a tool: the points of one term at every date

**Paper:** `lem:small`, `lem:small-lists`.

**`PtsLog`**: the log of trees of a term has the points of its span, one version for each event on it.  `pts_start`, `pts_event`, `PtsLog.rest`: this stays true along the dates; `pts_top`, `pts_read`: the present points, and the list of any date in `≲ 1 + ` its length.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (Turns)

variable {q : Site} {t : BelowHalf.Term} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now cur : ℕ} {L : Log Trie} {date : ℕ → ℕ} {ver : ℕ → Trie}

theorem Site.Good.wide_deep (hq : q.Good) : q.b - q.a ≤ 2 ^ q.deep := by
  have h : (q.b - q.a).toNat < 2 ^ q.deep := hq.logs.1 ▸ lt_scale _
  have : ((q.b - q.a).toNat : ℤ) ≤ 2 ^ q.deep := by exact_mod_cast h.le
  omega

theorem Site.Good.deep_le (h : q.Good) : q.deep ≤ lg q.n := h.logs.1 ▸ DynLIS.CubeBlock.K3.lg_mono (by have := h.slab; omega)

/-- **The versions of the tree of points** of the term `t`. -/
structure PtsLog (q : Site) (t : BelowHalf.Term) (L : Log Trie) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) (date : ℕ → ℕ) (ver : ℕ → Trie) : Prop where
  track : Track q.n L (evT t act) s₀ now date ver
  state : ∀ i ≤ L.size, (ver i).Ok q.deep q.a q.b ∧ (ver i).points = band (Z (date i)) t.l t.w

/-- The price of the trees of points. -/
def Site.pen (q : Site) : ℕ := 3 * lg q.n + 2 * Log.price₂.1.unit q.n 0 + 6

theorem Slight.pen : Slight Site.pen := (((Slight.const 3).mul .log).add ((Slight.const 2).mul (.price _))).add (.const 6)

theorem PtsLog.rest (h : PtsLog q t L Z act s₀ now date ver) (h0 : evT t act now = 0) : PtsLog q t L Z act s₀ (now + 1) date ver := ⟨h.track.keep h0, h.state⟩

/-- **The birth.** -/
theorem pts_start (hG : Given q Z act s₀ now) (t : BelowHalf.Term) : let T := Trie.fill q.deep q.a q.b (band (Z s₀) t.l t.w)
    (∃ date ver, PtsLog q t (Log.start q.n s₀ T.val).val Z act s₀ s₀ date ver) ∧ T.cost + (Log.start q.n s₀ T.val).cost ≤ q.pen * ((band (Z s₀) t.l t.w).length + 1) := by
  have hq := hG.site
  have hh := hG.story.holds le_rfl hG.story.span
  obtain ⟨a1, a2, a3⟩ := Trie.fill_spec hq.wide_deep hq.slab.1 (sorted_band hh.sorted t.l t.w) fun z hz => (hh.inside z (mem_band.1 hz).1).1
  intro T
  obtain ⟨b1, b2, b3⟩ := (Log.price₂.2 Trie q.n).1 s₀ T.val (fun i => s₀ + i) (fun _ => T.val) (fun i j h => Nat.add_lt_add_left h s₀) (Nat.add_zero _) rfl
  refine ⟨⟨_, _, Track.start b1 (Nat.add_zero _) b2, fun i hi => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := by omega
    exact ⟨a1, a2⟩
  · have d := hq.deep_le
    have e1 : (q.deep + 1) * (band (Z s₀) t.l t.w).length ≤ (lg q.n + 1) * (band (Z s₀) t.l t.w).length := Nat.mul_le_mul_right _ (by omega)
    have e2 : q.pen * ((band (Z s₀) t.l t.w).length + 1) = (lg q.n + 1) * (band (Z s₀) t.l t.w).length + (2 * lg q.n + 2 * Log.price₂.1.unit q.n 0 + 5) * (band (Z s₀) t.l t.w).length + q.pen := by unfold Site.pen; ring
    have e3 : q.pen = 3 * lg q.n + 2 * Log.price₂.1.unit q.n 0 + 6 := rfl
    change T.cost ≤ _ at a3
    omega

/-- The present tree. -/
theorem pts_top (h : PtsLog q t L Z act s₀ cur date ver) (hS : Story q Z act s₀ now) (hc : cur ≤ now) : L.top.val = some (ver L.size) ∧ L.top.cost ≤ Log.price₂.1.unit q.n 0 ∧
    (ver L.size).Ok q.deep q.a q.b ∧ (ver L.size).points = band (Z cur) t.l t.w := by
  obtain ⟨-, -, ⟨t2, t3⟩, -⟩ := (Log.price₂.2 Trie q.n).2 L date ver h.track.is
  obtain ⟨a, b⟩ := h.state _ le_rfl
  refine ⟨t2, t3, a, b.trans ?_⟩
  obtain ⟨c1, c2, c3, -⟩ := h.track.quiet h.track.le le_rfl
  rw [h.track.size]
  exact (hS.quiet c1 c2 hc c3).symm

/-- **An event on the span**, `≲ 1`. -/
theorem pts_event (hG : Given q Z act s₀ now) (hc : cur < now) (h : PtsLog q t L Z act s₀ cur date ver) {a : Bool × Point} (ha : act cur = some a) (hs : t.Sees a.2.2) : let T := treeT q a.1 a.2 (L.top.val.getD .nil)
    (∃ date ver, PtsLog q t (L.push (cur + 1) T.val).val Z act s₀ (cur + 1) date ver) ∧ L.top.cost + T.cost + (L.push (cur + 1) T.val).cost ≤ q.pen := by
  have hq := hG.site
  have h0 := h.track.le
  have tr := hG.story.at_ h0 hc ha
  have Y := hG.story.holds h0 hc.le
  have Y' := hG.story.holds (h0.trans (Nat.le_succ _)) hc
  obtain ⟨t1, t2, t3, t4⟩ := pts_top h hG.story hc.le
  intro T
  have hab := hq.slab.1
  have key : T.val.Ok q.deep q.a q.b ∧ T.val.points = band (Z (cur + 1)) t.l t.w ∧ T.cost ≤ q.deep + 1 := by
    change (treeT q a.1 a.2 (L.top.val.getD .nil)).val.Ok _ _ _ ∧ (treeT q a.1 a.2 (L.top.val.getD .nil)).val.points = _ ∧ (treeT q a.1 a.2 (L.top.val.getD .nil)).cost ≤ _
    rw [t1, Option.getD_some]
    unfold treeT
    cases hup : a.1 with
    | true =>
      rw [hup] at tr
      obtain ⟨k1, k2⟩ : a.2 ∈ Z (cur + 1) ∧ Z cur = (Z (cur + 1)).erase a.2 := tr
      have nd := (show (Z _).Nodup from Y'.sorted.imp fun {a b} (h : a.1 < b.1) e => by rw [e] at h; exact lt_irrefl _ h)
      have m : ∀ y, y ∈ Z cur ↔ y ≠ a.2 ∧ y ∈ Z (cur + 1) := fun y => by rw [k2, nd.mem_erase_iff]
      have far : ∀ y ∈ (ver L.size).points, y.1 ≠ a.2.1 := fun y hy e => by
        rw [t4] at hy
        obtain ⟨m1, m2⟩ := (m y).1 (mem_band.1 hy).1
        exact m1 (DynLIS.CubeBlock.K4.eq_of_fst Y'.sorted m2 k1 e)
      obtain ⟨p1, p2, -, p4⟩ := Trie.put_spec t3 (Y'.inside _ k1).1.1 (Y'.inside _ k1).1.2 hq.wide_deep far
      rw [if_pos rfl]
      refine ⟨p1, Trie.sorted_ext (Trie.points_in hab p1).2 (sorted_band Y'.sorted _ _) fun y => ?_, p4⟩
      rw [p2, t4, mem_band, mem_band, m]
      constructor
      · rintro (rfl | ⟨⟨-, h1⟩, h2⟩)
        · exact ⟨k1, hs⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases e : y = a.2
        · exact .inl e
        · exact .inr ⟨⟨e, h1⟩, h2⟩
    | false =>
      rw [hup] at tr
      obtain ⟨k1, k2⟩ : a.2 ∈ Z cur ∧ Z (cur + 1) = (Z cur).erase a.2 := tr
      have nd := (show (Z _).Nodup from Y.sorted.imp fun {a b} (h : a.1 < b.1) e => by rw [e] at h; exact lt_irrefl _ h)
      obtain ⟨p1, p2, p3⟩ := Trie.del_spec (i := a.2.1) t3 (Y.inside _ k1).1.1 (Y.inside _ k1).1.2 hq.wide_deep
      rw [if_neg Bool.false_ne_true]
      refine ⟨p1, Trie.sorted_ext (Trie.points_in hab p1).2 (sorted_band Y'.sorted _ _) fun y => ?_, p3⟩
      rw [p2, t4, mem_band, mem_band, k2, nd.mem_erase_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨fun e => h3 (by rw [e]), h1⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h2, h3⟩, fun e => h1 (DynLIS.CubeBlock.K4.eq_of_fst Y.sorted h2 k1 e)⟩
  obtain ⟨k1, k2, k3⟩ := key
  obtain ⟨-, f2⟩ := h.track.few hq (hG.life t le_rfl h0 hc.le)
  have L1 := h.track.is.congr (ver' := fun i => if i ≤ L.size then ver i else T.val) (next_mono h.track) (fun i hi => if_pos hi) (fun i hi => if_pos hi)
  have new : nextDate L date (cur + 1) (L.size + 1) = cur + 1 := by unfold nextDate; rw [if_neg (by omega)]; omega
  have old : ∀ i ≤ L.size, nextDate L date (cur + 1) i = date i := fun i hi => if_pos hi
  obtain ⟨r1, -⟩ := (Log.price₂.2 Trie q.n).2 L _ _ L1
  obtain ⟨q1, q2, q3⟩ := r1 (cur + 1) T.val f2 new (if_neg (by omega))
  refine ⟨⟨_, _, h.track.push (evT_eq_one.2 ⟨a, ha, hs⟩) q2 q1, fun i hi => ?_⟩, ?_⟩
  · rw [q2] at hi
    rcases Nat.lt_or_ge L.size i with g | g
    · obtain rfl : i = L.size + 1 := by omega
      rw [if_neg (by omega), new]; exact ⟨k1, k2⟩
    · rw [if_pos g, old i g]; exact h.state i g
  · have d := hq.deep_le
    unfold Site.pen
    omega

/-- **The points of any date**, `≲ 1 + ` their number. -/
theorem pts_read (h : PtsLog q t L Z act s₀ cur date ver) (hq : q.Good) (hS : Story q Z act s₀ now) (hc : cur ≤ now) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ cur) :
    (ptsT L s).val = band (Z s) t.l t.w ∧ (ptsT L s).cost ≤ q.pen * ((band (Z s) t.l t.w).length + 1) := by
  obtain ⟨-, -, -, t3, -⟩ := (Log.price₂.2 Trie q.n).2 L date ver h.track.is
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := t3 s (h.track.zero ▸ h1)
  obtain ⟨b1, b2⟩ := h.state _ a1
  obtain ⟨c1, c2, c3, -⟩ := h.track.quiet h1 h2
  have e : (L.find s).val = evs (evT t act) s₀ s := a2.trans (h.track.find h1 h2)
  have e' : band (Z (date (L.find s).val)) t.l t.w = band (Z s) t.l t.w := by rw [e]; exact (hS.quiet c1 c2 (h2.trans hc) c3).symm
  obtain ⟨g1, g2, -⟩ := Trie.list_spec b1 []
  rw [b2, e'] at g1 g2
  unfold ptsT
  simp only [val_bind, cost_bind, a4, Option.getD_some]
  refine ⟨by rw [g1, List.append_nil], ?_⟩
  have d := hq.deep_le
  have e1 : (2 * q.deep + 1) * (band (Z s) t.l t.w).length ≤ (2 * lg q.n + 1) * (band (Z s) t.l t.w).length := Nat.mul_le_mul_right _ (by omega)
  have e2 : q.pen * ((band (Z s) t.l t.w).length + 1) = (2 * lg q.n + 1) * (band (Z s) t.l t.w).length + (lg q.n + 2 * Log.price₂.1.unit q.n 0 + 5) * (band (Z s) t.l t.w).length + q.pen := by unfold Site.pen; ring
  have e3 : q.pen = 3 * lg q.n + 2 * Log.price₂.1.unit q.n 0 + 6 := rfl
  omega

end RangeLIS.Curve.Little
