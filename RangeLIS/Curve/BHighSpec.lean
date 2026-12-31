import RangeLIS.Curve.BStory
import RangeLIS.Curve.TCross
import RangeLIS.Curve.TStanding

/-!
# B4, a high cell: the legs at a date

**Paper:** `lem:small`, `lem:small-lists`.

* `band_dates`: the points of a span between two dates, one step for every event on the span (`Dates` of R5); so `legs_path`, `score_masks`.
* `read_one`, `read_two`: the readers of a state are right for the extended legs.
* `tree_cost`: the trees of T2 for the four ends, `≲ 1 + r`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band sorted_band mem_band)
open RangeLIS.BelowHalf.Piece (Turns Keep winOf winOf_covers Rim mark mark_mem band_out)
open RangeLIS.BelowHalf.Meet (Mat Rising Edit)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ last : ℕ} {t : Term} {l : Lay}

/-! ### Between two dates -/

theorem span_good (h : Story q Z act s₀ last) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ last) (t : Term) : Sorted (band (Z s) t.l t.w) ∧ ((band (Z s) t.l t.w).map Prod.snd).Nodup ∧ (band (Z s) t.l t.w).length ≤ q.n := by
  have Y := h.holds h1 h2
  exact ⟨sorted_band Y.sorted _ _, Y.heights.sublist (List.filter_sublist.map _), (List.length_filter_le _ _).trans Y.size⟩

/-- There is at most one point for each label. -/
theorem span_few (h : Story q Z act s₀ last) (hq : q.Good) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ last) (t : Term) : ((band (Z s) t.l t.w).length : ℤ) ≤ q.e := by
  have Y := h.holds h1 h2
  have hh := hq.labels
  have nd := (span_good h h1 h2 t).2.1
  have sub : ((band (Z s) t.l t.w).map Prod.snd).toFinset ⊆ Finset.Ioc q.d q.e := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_Ioc.2 (Y.inside c (List.mem_filter.1 hc).1).2
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Ioc] at c
  omega

/-- **The points of the span between two dates**: one step for every event on it. -/
theorem band_dates (h : Story q Z act s₀ last) (t : Term) {u : ℕ} (hu : s₀ ≤ u) : ∀ {v : ℕ}, u ≤ v → v ≤ last → Dates (evs (evT t act) u v) (band (Z u) t.l t.w) (band (Z v) t.l t.w) := by
  intro v huv
  induction v, huv using Nat.le_induction with
  | base => intro hv; rw [evs_self]; obtain ⟨a, b, -⟩ := span_good h hu hv t; exact .refl a b
  | succ v huv ih =>
    intro hv
    have D := ih (by omega)
    rw [evs_succ _ huv]
    rcases Nat.eq_zero_or_pos (evT t act v) with e | e
    · rw [e, Nat.add_zero, h.quiet (t := t) (hu.trans huv) (Nat.le_succ v) hv (by rw [evs_succ _ le_rfl, evs_self, e])]
      exact D
    · have e1 : evT t act v = 1 := by have := evT_one t act v; omega
      obtain ⟨a, ha, -⟩ := evT_eq_one.1 e1
      have tr := h.at_ (hu.trans huv) hv ha
      rw [e1]
      cases hup : a.1 with
      | false =>
        rw [hup] at tr
        rw [tr.2, band_out (h.holds (hu.trans huv) (by omega)).sorted]
        exact .gone _ D
      | true =>
        rw [hup] at tr
        obtain ⟨g1, g2, -⟩ := span_good h (show s₀ ≤ v + 1 by omega) hv t
        exact .came a.2 D g1 g2 (by rw [tr.2, band_out (h.holds (by omega) hv).sorted])

/-- **The change of the raw scores of a term** is one mask for every event on its span. -/
theorem score_masks (h : Story q Z act s₀ last) (hq : q.Good) (t : Term) (ht : t.l ≤ t.v ∧ t.h ≤ t.w) {u v : ℕ} (hu : s₀ ≤ u) (huv : u ≤ v) (hv : v ≤ last) :
    Masks (full t.l t.h t.v t.w) (evs (evT t act) u v) fun x j => Story.T q Z v x j - Story.T q Z u x j := by
  have a := Masks.cut (a := t.l) (b := t.h) (c := t.v) (d := t.w) le_rfl ht.2 ht.1 le_rfl (lossMasks _ _ _ q.a q.b t.l t.w hq.slab.1 (band_dates h t hu huv hv))
  refine a.congr fun x j f => ?_
  obtain ⟨f1, f2⟩ := feas_full.1 f
  have e : ∀ W : List Point, trans (band W t.l t.w) q.a q.b x j = trans W q.a q.b x j := fun W =>
    trans_band (t := t) (by unfold band; rw [List.filter_filter]; simp) f1.1 f2.2
  rw [e, e]; rfl

/-! ### The pivots -/

/-- The pivots of a layer as marks. -/
theorem lay_marks (hr : Rim q.spot t l.ps) : RangeLIS.BelowHalf.Sel.Marks q.a q.b 0 l.last l.pt := hr.marks

theorem legs_path (h : Story q Z act s₀ last) (hq : q.Good) (hr : Rim q.spot t l.ps) {u v : ℕ} (hu : s₀ ≤ u) (huv : u ≤ v) (hv : v ≤ last) :
    Path (full t.l t.h 0 l.last) (evs (evT t act) u v) (l.one q t (Z u)) (l.one q t (Z v)) ∧ Path (full 0 l.last t.v t.w) (evs (evT t act) u v) (l.two q t (Z u)) (l.two q t (Z v)) :=
  legPath _ _ _ _ _ _ _ _ _ _ _ _ _ (band_dates h t hu huv hv) (lay_marks hr) (by have := hq.slope; have := hq.labels; omega)

theorem legs_rising (h : Story q Z act s₀ last) (hq : q.Good) (hr : Rim q.spot t l.ps) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ last) :
    Rising (full t.l t.h 0 l.last) (l.one q t (Z s)) ∧ Rising (full 0 l.last t.v t.w) (l.two q t (Z s)) := by
  obtain ⟨a, b, -⟩ := span_good h h1 h2 t
  have := hq.slope
  have := hq.labels
  exact ⟨first_rising a b (lay_marks hr) (by omega) _ _, second_rising a b (lay_marks hr) (by omega) _ _⟩

/-! ### The readers of a state -/

theorem read_one (hK : Quick K V PL PS) (hq : q.Good) (hr : Rim q.spot t l.ps) {Y : List Point} {st : σl} {k a : ℕ} (h : V.legs q.spot st (winOf t k) (band Y t.l t.w) l.ps.toList a) :
    (readA K q l st).Reads (full t.l t.h 0 l.last) (l.one q t Y) (PL.unit q.n 0 + 1) := fun x p f => by
  obtain ⟨f1, f2⟩ := feas_full.1 f
  have m := (mark_mem f2.1 f2.2).2
  have i := (hr.inside p f2.1 f2.2).2
  simp only [readA, extA, Lay.htT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, Lay.one, legFirst]
  change ((if x ≤ (l.pt p).2 then _ else _) : Steps ℤ).val = _ ∧ 1 + 0 + ((if x ≤ (l.pt p).2 then _ else _) : Steps ℤ).cost ≤ _
  by_cases c : x ≤ (l.pt p).2
  · have := ((hK.legs q.spot hq.spot.scale.1).1 _ _ _ _ _ h _ _ m).1 x c ((winOf_covers t k _ _).2 ⟨f1.1, i.2⟩)
    rw [if_pos c, if_pos c]
    have b : ((K.legs q.spot).readF st p.toNat x).cost ≤ PL.unit q.n 0 := this.2
    exact ⟨this.1, by omega⟩
  · rw [if_neg c, if_neg c]
    exact ⟨rfl, by simp only [cost_pure]; omega⟩

theorem read_two (hK : Quick K V PL PS) (hq : q.Good) (hr : Rim q.spot t l.ps) {Y : List Point} {st : σl} {k a : ℕ} (h : V.legs q.spot st (winOf t k) (band Y t.l t.w) l.ps.toList a) :
    (readC K q l st).Reads (full 0 l.last t.v t.w) (l.two q t Y) (PL.unit q.n 0 + 1) := fun p j f => by
  obtain ⟨f2, f1⟩ := feas_full.1 f
  have m := (mark_mem f2.1 f2.2).2
  have i := (hr.inside p f2.1 f2.2).2
  simp only [readC, extC, Lay.htT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, Lay.two, legSecond]
  change ((if (l.pt p).2 ≤ j then _ else _) : Steps ℤ).val = _ ∧ 1 + 0 + ((if (l.pt p).2 ≤ j then _ else _) : Steps ℤ).cost ≤ _
  by_cases c : (l.pt p).2 ≤ j
  · have := ((hK.legs q.spot hq.spot.scale.1).1 _ _ _ _ _ h _ _ m).2 j c ((winOf_covers t k _ _).2 ⟨i.1.le, f1.2⟩)
    rw [if_pos c, if_pos c]
    have b : ((K.legs q.spot).readB st p.toNat j).cost ≤ PL.unit q.n 0 := this.2
    exact ⟨this.1, by omega⟩
  · rw [if_neg c, if_neg c]
    exact ⟨rfl, by simp only [cost_pure]; omega⟩

/-! ### The trees -/

/-- Without an eligible pivot. -/
theorem edge_empty {r₀ r₁ : ℤ} (h : r₁ < r₀) (c₀ c₁ : ℤ) (w : ℤ → Steps ℤ) (m : Entry) : (edgeTreeT r₀ r₁ c₀ c₁ w m).cost ≤ 9 := by
  have e : (r₁ - r₀).toNat = 0 := by omega
  unfold edgeTreeT
  rw [e]
  simp only [countT, RangeLIS.BelowHalf.Sel.Tree.build, val_bind, cost_bind, val_pure, cost_pure, cost_tick, val_appendL, cost_appendL, val_toArrayL, cost_toArrayL, List.nil_append]
  rw [RangeLIS.BelowHalf.Sel.Tree.make]
  simp

/-- **The trees for one end**, `≲ 1 + r`. -/
theorem tree_cost {PE : Price} (hE : EdgeTreeGood PE) {n κ : ℕ} {A C : Mat} (st : σl) (hA : (readA K q l st).Reads (full t.l t.h 0 l.last) A κ) (hC : (readC K q l st).Reads (full 0 l.last t.v t.w) C κ)
    (rA : Rising (full t.l t.h 0 l.last) A) (rC : Rising (full 0 l.last t.v t.w) C) (ht : t.l ≤ t.h ∧ t.v ≤ t.w) (hn : t.h - t.l ≤ n ∧ t.w - t.v ≤ n ∧ l.last ≤ n) (hb : ∀ s, 0 ≤ l.end_ false s ∧ l.end_ true s ≤ l.last) (a s : Bool) :
    (edgeOf K q t l st a s).cost ≤ (PE.unit n κ + 9) * (l.ps.size + 1) := by
  have big : 9 ≤ (PE.unit n κ + 9) * (l.ps.size + 1) := by nlinarith [Nat.zero_le (PE.unit n κ), Nat.zero_le l.ps.size]
  have le : ∀ r : ℤ, r ≤ l.last → PE.unit n κ * (r.toNat + 1) ≤ (PE.unit n κ + 9) * (l.ps.size + 1) := fun r hr => Nat.mul_le_mul (by omega) (by unfold Lay.last at hr; omega)
  obtain ⟨b1, b2⟩ := hb s
  cases a with
  | false =>
    change (edgeTreeT (l.end_ false s) l.last t.v t.w (fun p => readA K q l st (ends (boxOf t) false s) p) (readC K q l st)).cost ≤ _
    by_cases h : l.end_ false s ≤ l.last
    · have e : t.l ≤ ends (boxOf t) false s ∧ ends (boxOf t) false s ≤ t.h := by cases s <;> simp [ends, boxOf, ht.1]
      exact ((hE n κ _ _ t.v t.w _ _ (fun p => A (ends (boxOf t) false s) p) C h (by omega) ht.2 hn.2.1 (rising_full.2 fun u v a b h1 h2 h3 h4 h5 h6 => rising_full.1 rC u v a b (by omega) h2 h3 h4 h5 h6)
        (fun p h1 h2 => hA _ _ (feas_full.2 ⟨e, by omega, h2⟩)) fun p j f => hC p j (by have := feas_full.1 f; exact feas_full.2 ⟨⟨by omega, this.1.2⟩, this.2⟩)).2).trans (le _ (by omega))
    · exact (edge_empty (not_le.1 h) _ _ _ _).trans big
  | true =>
    change (edgeTreeT (-l.end_ true s) (-0) (-t.h) (-t.l) (fun p => readC K q l st (-p) (ends (boxOf t) true s)) fun p x => readA K q l st (-x) (-p)).cost ≤ _
    by_cases h : -l.end_ true s ≤ -0
    · have e : t.v ≤ ends (boxOf t) true s ∧ ends (boxOf t) true s ≤ t.w := by cases s <;> simp [ends, boxOf, ht.2]
      have rB := rising_full.1 (back_rising rA)
      exact ((hE n κ _ _ (-t.h) (-t.l) _ _ (fun p => C (-p) (ends (boxOf t) true s)) (back A) h (by omega) (by omega) (by omega)
        (rising_full.2 fun u v a b h1 h2 h3 h4 h5 h6 => rB u v a b (by omega) h2 h3 h4 h5 h6)
        (fun p h1 h2 => hC _ _ (feas_full.2 ⟨by omega, e⟩)) fun p x f => hA _ _ (by have := feas_full.1 f; exact feas_full.2 ⟨by omega, by omega, by omega⟩)).2).trans (le _ (by omega))
    · exact (edge_empty (not_le.1 h) _ _ _ _).trans big

end RangeLIS.Curve.Little
