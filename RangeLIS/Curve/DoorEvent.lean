import RangeLIS.Curve.DoorState

/-!
# The small tool: one event

**Paper:** `lem:query`, `lem:assignments`.

* `quad_keep`: a term that does not see the event keeps its cell and its selectors.
* `rewrap_one`: a term that sees it is again right.
* **`st_event`**: `smallEventT` with `storeL`, one date after the other; the cost is that of B4, of the selectors, and `≲ 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band incidentS incidentS_spec)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Few (quadAt moveCost)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ last i : ℕ} {a : Bool × Point}

theorem quad_succ (ha : act (s₀ + i) = some a) : quadAt K q s₀ (Z s₀) act (i + 1) = (Few.quadEventT K q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act i)).val := by simp only [quadAt, ha]

/-- The terms that see the event. -/
theorem seen_spec (hG : Given q Z act s₀ last) (y : ℤ) : (incidentS y (partOf q (Z s₀))).val = (terms q (Z s₀)).filter (fun e => decide (e.term.Sees y)) ∧ (incidentS y (partOf q (Z s₀))).val.length ≤ q.fan ∧
    (incidentS y (partOf q (Z s₀))).cost ≤ 2 * q.fan + 3 ∧ Listed (terms q (Z s₀)).length ((terms q (Z s₀)).filter fun e => decide (e.term.Sees y)) := by
  have tf := tree_facts hG
  obtain ⟨n1, n2, n3⟩ := incidentS_spec (partOf_spec hG) y tf.deep
  have fan : q.fan = q.many * lg q.n + q.many + lg q.n + 1 + 1 := by unfold Site.fan; ring
  exact ⟨n1, n2.trans (by omega), n3.trans (by rw [fan]; nlinarith), tf.listed.sub List.filter_sublist⟩

theorem quad_keep (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hi : s₀ + i < last) (ha : act (s₀ + i) = some a) {e : Item} (he : e ∈ terms q (Z s₀)) (hs : ¬ e.term.Sees a.2.2) :
    (quadAt K q s₀ (Z s₀) act (i + 1)).tri.cell e = (quadAt K q s₀ (Z s₀) act i).tri.cell e ∧ ((quadAt K q s₀ (Z s₀) act (i + 1)).fast.get e.id).val = ((quadAt K q s₀ (Z s₀) act i).fast.get e.id).val := by
  obtain ⟨t1, t2, FC, FE, c1, c2, -⟩ := quad_tab hK hG hi.le
  obtain ⟨t1', t2', FC', FE', c1', c2', -⟩ := quad_tab hK hG (i := i + 1) (by omega)
  have tf := tree_facts hG
  obtain ⟨n1, -, -, n4⟩ := seen_spec hG a.2.2
  refine ⟨?_, ?_⟩
  · rw [t1, t1', tri_moves (parts_good hK) hG hi he, ha]; exact if_neg hs
  · have f1 : (quadAt K q s₀ (Z s₀) act (i + 1)).fast = (Few.fastsEventT K q (s₀ + i + 1) (quadAt K q s₀ (Z s₀) act (i + 1)).tri.cells ((terms q (Z s₀)).filter fun e => decide (e.term.Sees a.2.2)) (quadAt K q s₀ (Z s₀) act i).fast).val := by
      have e1 : (quadAt K q s₀ (Z s₀) act (i + 1)).fast = (Few.moveT K q (s₀ + i + 1) a.2 (quadAt K q s₀ (Z s₀) act (i + 1)).tri (quadAt K q s₀ (Z s₀) act i).fast).val := by
        rw [quad_succ ha]; simp only [Few.quadEventT, val_bind, val_pure]
      rw [e1]; simp only [Few.moveT, val_bind, t2', n1]
    obtain ⟨F, g1, -, g3, -⟩ := Few.fasts_event K q (s₀ + i + 1) c1' c2 (fun x hx => n4.small x hx) (List.pairwise_map.2 n4.apart)
    rw [← f1] at g1
    have hn := (place_of hG he).1.le
    rw [(table_at g1 hn).1.1, (table_at c2 hn).1.1]
    refine g3 _ fun x hx h => hs ?_
    obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
    have hx' := (place_of hG x1).2
    rw [show x.id = e.id by exact_mod_cast h, (place_of hG he).2, Option.some_inj] at hx'
    rw [hx']; exact of_decide_eq_true x2

/-- **A term that sees the event.** -/
theorem rewrap_one (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hi : s₀ + i < last) (ha : act (s₀ + i) = some a) {e : Item} (he : e ∈ terms q (Z s₀)) (hs : e.term.Sees a.2.2) {D : Few.Quad σs σl} {x : Small σs σl}
    (h : WrapIs q Z act s₀ (s₀ + i) D e x) : let r := rewrapT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) e.id x
    WrapIs q Z act s₀ (s₀ + i + 1) (quadAt K q s₀ (Z s₀) act (i + 1)) e r.val ∧ r.cost ≤ q.wrap := by
  have hi' : s₀ + (i + 1) ≤ last := by omega
  obtain ⟨t1, t2, FC, FE, c1, c2, c3⟩ := quad_tab hK hG hi'
  generalize quadAt K q s₀ (Z s₀) act (i + 1) = D' at *
  have tf := tree_facts hG
  have hn := (place_of hG he).1.le
  obtain ⟨g1, g2⟩ := (table_at c1 hn).1
  obtain ⟨k1, k2⟩ := (table_at c2 hn).1
  have look : tableGood.1.unit (terms q (Z s₀)).length 0 ≤ q.look := (far tableGood.1).2 q.n _ tf.poly
  obtain ⟨date, ver, p⟩ := h.pts
  obtain ⟨p1, p2⟩ := pts_event hG hi p ha hs
  obtain ⟨y, y1, y2⟩ := (tri_state (parts_good hK) hG (i + 1) hi').cell tf he
  rw [← t1] at y1
  have y1' : FC e.id = some y := g1.symm.trans y1
  dsimp only
  have w : q.wrap = q.pen + 3 * q.look + Log.price₂.1.unit q.n 0 + q.ws.length + 4 := rfl
  rcases c3 e he with ⟨hk, c, E, z1, z2⟩ | ⟨hk, o, z1⟩
  · rw [z1, Option.some_inj] at y1'
    subst y1'
    obtain ⟨-, b, k, date', ver', hh⟩ := y2
    have pos : c.log.size ≠ 0 := by
      rw [hh.track.size, ← Nat.add_assoc, evs_succ _ (Nat.le_add_right _ _), b, evT_eq_one.2 ⟨a, ha, hs⟩]; omega
    obtain ⟨-, -, ⟨l1, l2⟩, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log date' ver' hh.track.is
    have len := (hh.state _ le_rfl).length_eq
    rw [hh.count] at len
    have tc : (turnedT c).cost = c.log.top.cost + (q.ws.length + 1) := by simp only [turnedT, cost_bind, l1, cost_mapL, cost_pure, Nat.add_zero]; rw [← len]
    have v : (rewrapT q (s₀ + i + 1) a.1 a.2 D' e.id x).val = .inl ⟨q, c, E, ((Sum.elim SmallHigh.P SmallFlat.P x).push (s₀ + i + 1) (treeT q a.1 a.2 ((Sum.elim SmallHigh.P SmallFlat.P x).top.val.getD .nil)).val).val, (turnedT c).val, #[]⟩ := by
      simp only [rewrapT, val_bind, g1, k1, z1, z2, val_pure]
    refine ⟨?_, ?_⟩
    · rw [v]; exact ⟨rfl, hk, g1.trans z1, k1.trans z2, by rw [if_neg pos], p1⟩
    · simp only [rewrapT, cost_bind, g1, k1, z1, z2, cost_pure, tc]; omega
  · have v : (rewrapT q (s₀ + i + 1) a.1 a.2 D' e.id x).val = .inr ⟨q, o, ((Sum.elim SmallHigh.P SmallFlat.P x).push (s₀ + i + 1) (treeT q a.1 a.2 ((Sum.elim SmallHigh.P SmallFlat.P x).top.val.getD .nil)).val).val⟩ := by
      simp only [rewrapT, val_bind, g1, z1, val_pure]
    refine ⟨?_, ?_⟩
    · rw [v]; exact ⟨rfl, hk, g1.trans z1, p1⟩
    · simp only [rewrapT, cost_bind, g1, z1, cost_pure]; omega

/-- **One event of the tool**, with its list of terms. -/
theorem st_event (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hi : s₀ + i < last) (ha : act (s₀ + i) = some a) {Y : SmallSt σs σl} {l : List (Small σs σl)} (h : StIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) Y l)
    {v : PaperText.Below.Ev} (hv : v.ins = a.1 ∧ v.c = a.2) : let r := smallEventT K (s₀ + i + 1) v Y; let l' := Ind.Comp.storeL r.val.2 l
    StIs q Z act s₀ (s₀ + i + 1) (quadAt K q s₀ (Z s₀) act (i + 1)) r.val.1 l'.val ∧ r.cost + l'.cost ≤ ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 5) * q.S + moveCost K q s₀ (Z s₀) act i := by
  obtain ⟨hs, hD, len, F, f1, f2⟩ := h
  have hi' : s₀ + (i + 1) ≤ last := by omega
  obtain ⟨t1, t2, -⟩ := quad_tab hK hG hi.le
  obtain ⟨t1', t2', -⟩ := quad_tab hK hG hi'
  have tf := tree_facts hG
  obtain ⟨n1, n2, n3, n4⟩ := seen_spec hG a.2.2
  have look : tableGood.1.unit (terms q (Z s₀)).length 0 ≤ q.look := (far tableGood.1).2 q.n _ tf.poly
  set es := (terms q (Z s₀)).filter fun e => decide (e.term.Sees a.2.2) with hes
  have sees : ∀ e ∈ es, e ∈ terms q (Z s₀) ∧ e.term.Sees a.2.2 := fun e he => by
    obtain ⟨x, y⟩ := List.mem_filter.1 he; exact ⟨x, of_decide_eq_true y⟩
  have one : ∀ e ∈ es, ∀ x, F e.id = some x → WrapIs q Z act s₀ (s₀ + i + 1) (quadAt K q s₀ (Z s₀) act (i + 1)) e (rewrapT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) e.id x).val ∧
      (rewrapT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) e.id x).cost ≤ q.wrap := fun e he x hx => by
    obtain ⟨y, y1, -, y3⟩ := f2 e (sees e he).1
    rw [hx, Option.some_inj] at y1; subst y1
    exact rewrap_one hK hG hi ha (sees e he).1 (sees e he).2 y3
  obtain ⟨F', g1, g2, g3, g4⟩ := rewraps_spec (q := q) (s := s₀ + i + 1) (up := a.1) (z := a.2) (D := quadAt K q s₀ (Z s₀) act (i + 1)) (A := q.wrap) es Y.W F f1 n4 fun e he x hx => (one e he x hx).2
  obtain ⟨j1, j2, j3, j4⟩ := store_spec (rewrapsT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) es Y.W).val.2 l (by
    rw [g3, List.pairwise_filterMap]
    refine n4.apart.imp fun {x y} hxy u hu w hw => ?_
    obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨w', -, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact hxy)
  have v1 : (smallEventT K (s₀ + i + 1) v Y).val = (⟨q, quadAt K q s₀ (Z s₀) act (i + 1), (rewrapsT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) es Y.W).val.1⟩, (rewrapsT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) es Y.W).val.2) := by
    simp only [smallEventT, val_bind, val_pure, hs, hD, hv.1, hv.2, ← quad_succ ha, t2', n1]
  have v2 : (smallEventT K (s₀ + i + 1) v Y).cost = (Few.quadEventT K q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act i)).cost + ((incidentS a.2.2 (partOf q (Z s₀))).cost + ((rewrapsT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) es Y.W).cost + 0)) := by
    simp only [smallEventT, cost_bind, cost_pure, hs, hD, hv.1, hv.2, ← quad_succ ha, t2', n1]
  dsimp only
  rw [v1, v2]
  refine ⟨⟨rfl, rfl, j1.trans len, F', g1, fun e he => ?_⟩, ?_⟩
  · obtain ⟨x, x1, x2, x3⟩ := f2 e he
    by_cases c : e.term.Sees a.2.2
    · have he' : e ∈ es := List.mem_filter.2 ⟨he, decide_eq_true c⟩
      refine ⟨_, g2.new e he' _ (by rw [x1]; rfl), ?_, (one e he' x x1).1⟩
      exact j3 (e.id, _) (by rw [g3]; exact List.mem_filterMap.2 ⟨e, he', by beta_reduce; rw [x1]; rfl⟩) (by rw [len]; exact (place_of hG he).1)
    · have off : ∀ y ∈ es, y.id ≠ e.id := fun y hy h => c (by
        have hy' := (place_of hG (sees y hy).1).2
        rw [h, (place_of hG he).2, Option.some_inj] at hy'
        rw [hy']; exact (sees y hy).2)
      obtain ⟨k1, k2⟩ := quad_keep (K := K) hK hG hi ha he c
      refine ⟨x, (g2.off _ fun y hy h => off y hy (by exact_mod_cast h)).trans x1, ?_, x3.keep (evT_eq_zero.2 fun b hb => by rw [ha, Option.some_inj] at hb; subst hb; exact c) k1 k2⟩
      rw [j2 _ fun w hw => ?_, x2]
      rw [g3] at hw
      obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.1 hw
      obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.1 hy'
      exact off y hy
  · have S1 : 1 ≤ q.S := hG.site.spot.scale.1
    have e1 := (tri_event (parts_good hK) hG (Nat.le_add_right _ _) hi ha (tri_state (parts_good hK) hG i hi.le)).2.2
    have e2 : (Few.quadEventT K q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act i)).cost = (triEventT K q (s₀ + i + 1) a.1 a.2 (triAt K q s₀ (Z s₀) act i)).cost + moveCost K q s₀ (Z s₀) act i := by
      have m : moveCost K q s₀ (Z s₀) act i = (Few.moveT K q (s₀ + i + 1) a.2 (quadAt K q s₀ (Z s₀) act (i + 1)).tri (quadAt K q s₀ (Z s₀) act i).fast).cost := by simp only [moveCost, ha]
      have d : (quadAt K q s₀ (Z s₀) act (i + 1)).tri = (triEventT K q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act i).tri).val := by rw [quad_succ ha]; simp only [Few.quadEventT, val_bind, val_pure]
      rw [m, d]; simp only [Few.quadEventT, cost_bind, cost_pure, t1, Nat.add_zero]
    have e3 : (rewrapsT q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ (Z s₀) act (i + 1)) es Y.W).val.2.length ≤ es.length := by rw [g3]; exact List.length_filterMap_le _ _
    rw [n1] at n2
    have w : q.look ≤ q.wrap ∧ 2 * q.look ≤ q.wrap := by unfold Site.wrap; omega
    have e4 : es.length * (q.wrap + 2 * tableGood.1.unit (terms q (Z s₀)).length 0 + 1) ≤ q.fan * (2 * q.wrap + 1) := Nat.mul_le_mul n2 (by omega)
    have e5 : (q.fan * (2 * q.wrap + 4) + 5) ≤ (q.fan * (2 * q.wrap + 4) + 5) * q.S := Nat.le_mul_of_pos_right _ S1
    have e6 : ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 5) * q.S = (parts PL PS).step q * q.S + (q.fan * (2 * q.wrap + 4) + 5) * q.S := by ring
    have e7 : q.fan * (2 * q.wrap + 4) = q.fan * (2 * q.wrap + 1) + 3 * q.fan := by ring
    rw [j4, e2]
    omega

end RangeLIS.Curve.Little
