module

public import RangeLIS.CubeBlock.FaceLegs

/-!
# The legs of one layer: `LegsGoodS`

**Proved here, from `SideGood`:** `faceLegs`: one `Price` for all `T`, `n`, `l`, `r`.

The parts are in `FaceLegs.lean`. Here: the build (`leg_build`), an event above the pivots (`leg_event_up`) and below them
(`leg_event_down`), the steps.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

open RangeLIS Steps K3

variable {σ : Type} {O : SideOps σ} {inv : SideInv σ} {R : Price} {T n k : ℕ} {l r : ℤ} {w : Win} {ps : List Point} {X : Grid}

theorem leg_build (h : SideGood O inv R) (hT : 1 ≤ T) {Y : Grid} (hY : Sorted Y) (sm : Small n l r Y) (low : Low T w Y l r) (st : Stairs ps)
    (hp : ∀ p ∈ ps, p ∈ w.pts Y l r) (hn : (w.pts Y l r).length ≤ n) : let out := (legOps O T n l r).build w (w.pts Y l r) ps
    legInv inv T n l r out.val w Y ps 0 ∧ out.cost ≤ 3 * ps.length + 4 + (2 * lg n + 2) * ((w.pts Y l r).length + 1) +
      2 * (R.unit (size n) 0 * ((w.pts Y l r).length + (ps.length + 1) * (1 + 800 * 2 ^ w.k))) := by
  have fit : ∀ z ∈ w.pts Y l r, Fit n z.2 := fun z hz => by
    obtain ⟨m, a, _⟩ := mem_pts.1 hz; exact sm.2.2 z m a.1 a.2
  have pts := pts_of hY fit
  have nd : ps.Nodup := st.imp fun h e => by rw [e] at h; exact lt_irrefl _ h.2
  have b : Base n l r w ps := ⟨⟨sm.1, sm.2.1⟩, st, ((List.subperm_of_subset nd hp).length_le).trans hn,
    fun p m => ⟨(mem_pts.1 (hp p m)).2.1, fit p (hp p m), (mem_pts.1 (hp p m)).2.2⟩⟩
  have pts' : ∀ q : Point → Bool, lis ((((w.pts Y l r).filter q).map (frame n l r).point).map Prod.snd) ≤ height T w.k :=
    fun q => (lis_part pts q).trans low
  have hl := (lis_turned (frame n l r) (code_grid (pts.sorted.filter _) fun z hz => pts.held z (List.mem_filter.1 hz).1)).trans_le
    (pts' fun z => !decide (High ps z))
  have U := side_build (k := w.k) h hT b.toWide (up_ready b) (cutS_reads _) (upper_grid pts.sorted pts.held) (upper_facts b pts hp) (pts' _)
  have D := side_build (k := w.k) h hT b.toWide (down_ready b) (turnS_reads _) (lower_grid pts.sorted pts.held) (lower_facts b pts) hl
  have e : backs (frame n l r) ps = (backS (frame n l r) ps []).val := by rw [(backS_run ps []).1, List.append_nil]; rfl
  have cu : (upper (frame n l r) ps (w.pts Y l r)).length ≤ (w.pts Y l r).length := by
    unfold upper; rw [List.length_map]; exact List.length_filter_le ..
  have cd : (lower (frame n l r) ps (w.pts Y l r)).length ≤ (w.pts Y l r).length := by
    unfold lower turned; rw [List.length_reverse, List.length_map, List.length_map]; exact List.length_filter_le ..
  have cb : (backs (frame n l r) ps).length = ps.length := by simp [backs]
  have cs := splitS_cost (F := frame n l r) b.len (w.pts Y l r) []
  simp only [legOps, legBuildS, val_bind, cost_bind, cost_tick, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, splitS_val st, val_pure, cost_pure,
    List.append_nil, (backS_run ps []).2, ← e]
  refine ⟨⟨b, pts, rfl, U.1, D.1⟩, ?_⟩
  have u2 := U.2; have d2 := D.2
  rw [List.length_map] at u2; rw [cb] at d2
  have mu : R.unit (size n) 0 * ((upper (frame n l r) ps (w.pts Y l r)).length + (ps.length + 1) * (1 + 800 * 2 ^ w.k)) ≤
    R.unit (size n) 0 * ((w.pts Y l r).length + (ps.length + 1) * (1 + 800 * 2 ^ w.k)) := by gcongr
  have md : R.unit (size n) 0 * ((lower (frame n l r) ps (w.pts Y l r)).length + (ps.length + 1) * (1 + 800 * 2 ^ w.k)) ≤
    R.unit (size n) 0 * ((w.pts Y l r).length + (ps.length + 1) * (1 + 800 * 2 ^ w.k)) := by gcongr
  omega

/-- What the report must say about one pivot. -/
def Told (w : Win) (l r : ℤ) (lo hi : Grid) (p : Point) (o : Option Band × Option Jump) : Prop :=
  (∀ i ≤ p.2, w.Covers i p.2 → (score hi (l, i) p ≠ score lo (l, i) p ↔ ∃ b ∈ o.1, b.Row i)) ∧
    ∀ j ≥ p.2, w.Covers p.2 j → score hi p (r, j) = score lo p (r, j) + bump o.2 j

variable {s : Face σ} {age : ℕ} {lo hi : Grid} {z : Point} {add : Bool}

theorem leg_event_up (h : SideGood O inv R) (hT : 1 ≤ T) (hs : legInv inv T n l r s w (if add then lo else hi) ps age) (ha : age < T)
    (hz : w.Holds z.2) (hf : Fit n z.2) (g : Grew lo hi z l r) (high : High ps z) : let out := (legOps O T n l r).event s z add
    out.val.1 = s ∧ legInv inv T n l r out.val.2.1 w (if add then hi else lo) ps (age + 1) ∧ out.val.2.2.length = ps.length ∧
      (∀ (t : ℕ) (p : Point) o, ps[t]? = some p → out.val.2.2[t]? = some o → Told w l r lo hi p o) ∧
      out.cost ≤ 2 * lg n + ps.length + 3 + R.unit (size n) 0 * (T + (ps.length + 1) * (1 + 800 * 2 ^ w.k)) := by
  obtain ⟨b, pts, piv, up, dn⟩ := hs
  obtain ⟨pl, ph⟩ := pts_both (w := w) g hf (by cases add; exacts [Or.inr pts, Or.inl pts])
  have t := pts_turn (w := w) g hz
  have same := lower_same (F := frame n l r) t high
  have E := side_event (s := s.up) (k := w.k) (add := add) (lo := upper (frame n l r) ps (w.pts lo l r)) (hi := upper (frame n l r) ps (w.pts hi l r))
    h hT b.toWide (up_ready b) (by cases add <;> exact up) ha (upper_turn t high) (upper_grid ph.sorted ph.held)
    ((past_point (K9.held ⟨g.left, g.right⟩ hf) b.held).2 high)
  have side : (sideS s.piv z).val = true := by rw [piv, sideS_val b.stairs]; exact decide_eq_true high
  have sc := sideS_cost b.len z
  rw [← piv] at sc
  obtain ⟨E1, E2, E3, E4⟩ := E
  rw [List.length_map] at E2 E4
  simp only [legOps, legEventS, val_bind, cost_bind, cost_tick, side, ↓reduceIte, val_mapL, cost_mapL, val_pure, cost_pure, E2, List.length_map]
  refine ⟨trivial, ⟨b, by cases add <;> assumption, piv, by cases add <;> exact E1, ?_⟩, trivial, fun i p o hp ho => ?_, by omega⟩
  · obtain ⟨a, h1, h2⟩ := dn
    exact ⟨a, by omega, by cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> [rw [same]; rw [← same]] <;> exact h2⟩
  · rw [List.getElem?_map] at ho
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.1 ho
    have m := List.mem_of_getElem? hp
    refine ⟨fun i hi hc => ?_, fun j hj hc => ?_⟩
    · rw [front_eq b ph m hi hc, front_eq b pl m hi hc, same]; simp
    · have k := pivot_key b m hj
      rw [after_eq b ph m hc, after_eq b pl m hc, E3 i _ I (by rw [List.getElem?_map, hp]; rfl) hI _ k.1 k.2,
        jump_spec b.M (by simp only [frame]; omega) I (by have := (b.piv p m).2.1.1; simp only [frame]; omega)]

theorem leg_event_down (h : SideGood O inv R) (hT : 1 ≤ T) (hs : legInv inv T n l r s w (if add then lo else hi) ps age) (ha : age < T)
    (hz : w.Holds z.2) (hf : Fit n z.2) (g : Grew lo hi z l r) (high : ¬ High ps z) : let out := (legOps O T n l r).event s z add
    out.val.1 = s ∧ legInv inv T n l r out.val.2.1 w (if add then hi else lo) ps (age + 1) ∧ out.val.2.2.length = ps.length ∧
      (∀ (t : ℕ) (p : Point) o, ps[t]? = some p → out.val.2.2[t]? = some o → Told w l r lo hi p o) ∧
      out.cost ≤ 2 * lg n + ps.length + 3 + R.unit (size n) 0 * (T + (ps.length + 1) * (1 + 800 * 2 ^ w.k)) := by
  obtain ⟨b, pts, piv, up, dn⟩ := hs
  obtain ⟨pl, ph⟩ := pts_both (w := w) g hf (by cases add; exacts [Or.inr pts, Or.inl pts])
  have t := pts_turn (w := w) g hz
  have same := upper_same (F := frame n l r) t high
  have cb : (backs (frame n l r) ps).length = ps.length := by simp [backs]
  have E := side_event (s := s.dn) (k := w.k) (add := add) (lo := lower (frame n l r) ps (w.pts lo l r)) (hi := lower (frame n l r) ps (w.pts hi l r))
    h hT b.toWide (down_ready b) (by cases add <;> exact dn) ha (lower_turn t high) (lower_grid ph.sorted ph.held)
    (past_turn.2 (mt (past_point (K9.held ⟨g.left, g.right⟩ hf) b.held).1 high))
  have side : (sideS s.piv z).val = false := by rw [piv, sideS_val b.stairs]; exact decide_eq_false high
  have sc := sideS_cost b.len z
  rw [← piv] at sc
  obtain ⟨E1, E2, E3, E4⟩ := E
  rw [cb] at E2 E4
  have sz : s.piv.size = (O.toggle s.dn ((frame n l r).turn ((frame n l r).point z))).val.2.length := by rw [E2, piv, List.size_toArray]
  simp only [legOps, legEventS, val_bind, cost_bind, cost_tick, side, Bool.false_eq_true, ↓reduceIte, val_pure, cost_pure, bandsS_cost, sz,
    bandsS_val, List.append_nil, List.length_map, List.length_zipIdx, List.length_reverse]
  refine ⟨trivial, ⟨b, by cases add <;> assumption, piv, ?_, by cases add <;> exact E1⟩, E2, fun i p o hp ho => ?_, by omega⟩
  · obtain ⟨a, h1, h2⟩ := up
    exact ⟨a, by omega, by cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> [rw [same]; rw [← same]] <;> exact h2⟩
  · have m := List.mem_of_getElem? hp
    have lt := (List.getElem?_eq_some_iff.1 hp).1
    rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_reverse (by rw [E2]; exact lt), E2] at ho
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.1 hx
    have fp := (b.piv p m).2.1
    refine ⟨fun i' hi hc => ?_, fun j hj hc => ?_⟩
    · dsimp only
      rw [Nat.zero_add, piv, getD_of hp, band_spec b.M I (by have := fp.2; simp only [frame]; omega) (by have := fp.1; simp only [frame]; omega)]
      rcases hi.eq_or_lt with rfl | lt
      · simp [score_self]
      · have k := back_key b m lt
        rw [front_eq b ph m hi hc, front_eq b pl m hi hc, E3 _ _ I (backs_get _ hp) hI _ k.1 k.2]
        by_cases c : In' I ((frame n l r).Y - (frame n l r).key ((frame n l r).clamp i')) <;> simp [c, lt]
    · rw [after_eq b ph m hc, after_eq b pl m hc, same]; simp [bump]

end K9

open K9 in
/-- **The legs of one layer.** One price for all thresholds, strips and bounds. -/
def faceLegs {σ : Type} (O : SideOps σ) (R : Price) :
    {P : Price // ∀ inv : ℕ → ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → List Point → σ → Grid → ℕ → Prop, SideGood O inv R →
      ∀ (T n : ℕ) (l r : ℤ), LegsGoodS (legOps O T n l r) (legInv inv T n l r) P T n l r} := by
  obtain ⟨P, hP⟩ := unit_bound R 1600 10
  refine ⟨P, fun inv h T n l r hT => ?_⟩
  have hP := hP n
  have lg1 := K3.one_le_lg n
  generalize hu : R.unit (size n) 0 = u at hP
  generalize hv : P.unit n 0 = v at hP
  refine ⟨fun s w X ps age hs => leg_reads h hT (by omega) hs, fun w Y ps hY sm low st hp hn => ?_, fun s w X ps age X' z add hs ha hz hf g => ?_⟩
  · obtain ⟨h1, h2⟩ := leg_build h hT hY sm low st hp hn
    refine ⟨h1, h2.trans ?_⟩
    rw [hu]
    generalize (w.pts Y l r).length = m
    generalize ps.length = q
    have e1 : 1 ≤ 2 ^ w.k := Nat.one_le_two_pow
    generalize 2 ^ w.k = E at e1
    have e2 : q + 1 ≤ (q + 1) * (1 + E) := Nat.le_mul_of_pos_right _ (by omega)
    calc 3 * q + 4 + (2 * lg n + 2) * (m + 1) + 2 * (u * (m + (q + 1) * (1 + 800 * E)))
        ≤ 4 * (m + (q + 1) * (1 + E)) + (2 * lg n + 2) * (m + (q + 1) * (1 + E)) + 2 * (u * (800 * (m + (q + 1) * (1 + E)))) := by
          gcongr
          · omega
          · omega
          · nlinarith
      _ = (1600 * u + 2 * lg n + 6) * (m + (q + 1) * (1 + E)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have g' : Grew (if add then X else X') (if add then X' else X) z l r := by cases add <;> exact g
    have hs' : legInv inv T n l r s w (if add then (if add then X else X') else (if add then X' else X)) ps age := by cases add <;> exact hs
    have key := if high : High ps z then leg_event_up h hT hs' ha hz hf g' high else leg_event_down h hT hs' ha hz hf g' high
    obtain ⟨h1, h2, h3, h4, h5⟩ := key
    refine ⟨by rw [h1]; exact hs, by cases add <;> exact h2, h3, h4, h5.trans ?_⟩
    rw [hu]
    generalize ps.length = q
    have e1 : 1 ≤ 2 ^ w.k := Nat.one_le_two_pow
    generalize 2 ^ w.k = E at e1
    have e2 : q + 1 ≤ (q + 1) * (1 + E) := Nat.le_mul_of_pos_right _ (by omega)
    calc 2 * lg n + q + 3 + u * (T + (q + 1) * (1 + 800 * E))
        ≤ (2 * lg n + 3) * (T + (q + 1) * (1 + E)) + u * (800 * (T + (q + 1) * (1 + E))) := by
          gcongr
          · nlinarith
          · nlinarith
      _ = (800 * u + 2 * lg n + 3) * (T + (q + 1) * (1 + E)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end DynLIS.CubeBlock
