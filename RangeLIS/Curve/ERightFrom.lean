import RangeLIS.Curve.ERightPrices
import RangeLIS.Curve.BHighGo

/-!
# E3, first change: the high cells of B4 are cells of E2

**Paper:** `lem:right`, `lem:small`, `lem:small-lists`, `lem:pick`.

* `turned_of`: an event of B4 (`StepIs`), for the points of the span alone.
* **`high_is`**: the state of a high cell of B4 (`Little.HighIs`) is what the selectors need (`HighIs`).
* **`fit_of`**: the fixed facts, from the partition and the birth.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (band layersS mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (Turns Keep Rim maskA maskB top' top_holds edit_low changed_iff score_band band_out band_top mark)
open RangeLIS.Curve.Little

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {q : Site} {t : BelowHalf.Term} {l : Lay} {Y Y' W : List Point} {z : Point} {up : Bool} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now k κ : ℕ}

/-! ### One event -/

theorem changed_band (hW : Sorted W) {p r : Point} (h1 : t.l ≤ p.2) (h2 : r.2 ≤ t.w) : WaveLIS.Changed (band W t.l t.w) z p r ↔ WaveLIS.Changed W z p r := by
  rw [changed_iff (sorted_band hW _ _), changed_iff hW, ← band_out hW, score_band h1 h2, score_band h1 h2]

theorem maskA_band (hr : Rim q.spot t l.ps) (hW : Sorted W) (x p : ℤ) : maskA q.spot t l.ps W z x p ↔ maskA q.spot t l.ps (band W t.l t.w) z x p := by
  unfold maskA BelowHalf.Ord.gridMask
  exact and_congr_right fun h => (changed_band hW (p := (q.a, x)) (r := mark l.ps p) h.1.1 (hr.inside p h.2.1 h.2.2).2.2).symm

theorem maskB_band (hr : Rim q.spot t l.ps) (hW : Sorted W) (p j : ℤ) : maskB q.spot t l.ps W z p j ↔ maskB q.spot t l.ps (band W t.l t.w) z p j := by
  unfold maskB BelowHalf.Ord.gridMask
  exact and_congr_right fun h => (changed_band hW (p := mark l.ps p) (r := (q.b, j)) (hr.inside p h.1.1 h.1.2).2.1.le h.2.2).symm

theorem told_congr {r : ℕ} {U : List Shift} {m m' : ℤ → ℤ → Prop} (h : Told r U m) (e : ∀ p y, m p y ↔ m' p y) : Told r U m' :=
  ⟨h.sorted, h.inside, fun p y => (e p y).symm.trans (h.mem p y)⟩

/-- **An event of B4, for the points of the span.** -/
theorem turned_of (hr : Rim q.spot t l.ps) (h : Turns up z Y Y') (hY : q.spot.Holds Y) (hY' : q.spot.Holds Y') (hz : t.Sees z.2) {v : LayVer σl} (hv : StepIs q t l Y Y' up z v κ) :
    Turned q t l up z (band Y t.l t.w) (band Y' t.l t.w) v.VA v.VC := by
  have hW := (top_holds (up := up) hY hY').sorted
  have e : top' up (band Y t.l t.w) (band Y' t.l t.w) = band (top' up Y Y') t.l t.w := by cases up <;> rfl
  refine ⟨?_, told_congr hv.one fun p x => by rw [e]; exact maskA_band hr hW x p, told_congr hv.two fun p j => by rw [e]; exact maskB_band hr hW p j⟩
  cases up with
  | true => exact ⟨mem_band.2 ⟨h.1, hz⟩, by rw [h.2, band_out hY'.sorted]⟩
  | false => exact ⟨mem_band.2 ⟨h.1, hz⟩, by rw [h.2, band_out hY.sorted]⟩

/-! ### The state -/

theorem forall_at {α β : Type} {R : α → β → Prop} : ∀ {A : List α} {B : List β}, List.Forall₂ R A B → ∀ {γ : ℕ} {a : α} {b : β}, A[γ]? = some a → B[γ]? = some b → R a b
  | _, _, .nil, γ, a, b, h, _ => by simp at h
  | _, _, .cons h H, 0, a, b, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2; exact h
  | _, _, .cons h H, γ + 1, a, b, h1, h2 => forall_at H (by simpa using h1) (by simpa using h2)

/-- **The state of a high cell of B4 is what the selectors need.** -/
theorem high_is {c : High σl} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {last : ℕ} (h : Little.HighIs K V q c Z act s₀ now k κ date ver) (hs : Story q Z act s₀ last) (hl : now ≤ last) : HighIs V q c Z act s₀ now k date ver where
  track := h.track
  len i hi := (h.state i hi).length_eq.symm
  state i hi γ l v h1 h2 := (forall_at (h.state i hi) h1 h2).legs
  turned i hi := by
    obtain ⟨cur, a, m⟩ := h.move i hi
    obtain ⟨d1, d2⟩ := m.date
    have past : date (i + 1) ≤ now := h.track.past (i + 1) hi
    have Y := hs.holds d2 (show cur ≤ last by omega)
    have Y' := hs.holds (show s₀ ≤ cur + 1 by omega) (show cur + 1 ≤ last by omega)
    refine ⟨a.1, a.2, fun γ l v h1 h2 => ?_⟩
    unfold spanAt
    rw [← m.same, d1]
    exact turned_of (h.lays l (List.mem_of_getElem? h1)).rim (hs.at_ d2 (by omega) m.act.1) Y Y' m.act.2 (forall_at m.step h1 h2)

/-! ### The fixed facts -/

/-- The pivots of the layers at the birth. -/
theorem build_lays (K : Kit σs σl) (q : Site) (s₀ : ℕ) (e : Item) : (highBuildT K q s₀ e).val.lays.map (fun l => l.ps.toList) = (fullT (layersS q.M q.ws e.pts).val.2).val := by
  have key : ∀ (k : ℕ) (Ps : List (List Point)), ((traverseL (layBuildT K q e k) Ps).val.map Prod.fst).map (fun l => l.ps.toList) = Ps := fun k Ps => by
    induction Ps with
    | nil => rfl
    | cons P Ps ih =>
      have e1 : (traverseL (layBuildT K q e k) (P :: Ps)).val = (layBuildT K q e k P).val :: (traverseL (layBuildT K q e k) Ps).val := by simp [traverseL]
      rw [e1, List.map_cons, List.map_cons, ih]
      congr 1
  exact key _ _

theorem mem_full {Ps : List (List Point)} {P : List Point} (h : P ∈ Ps) (h0 : P ≠ []) : P ∈ (fullT Ps).val := by
  simp only [fullT, val_bind, val_filterL, val_mapL]
  refine List.mem_map.2 ⟨P, h, if_neg ?_⟩
  simpa using h0

/-- **The fixed facts of a high cell.** -/
theorem fit_of (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high) {c : High σl} (ht : c.t = e.term) (hb : c.lays = (highBuildT K q s₀ e).val.lays)
    (hc : c.lays.length = q.ws.length) (hl : ∀ l ∈ c.lays, LayIs q c.t (Z s₀) k l κ) : Fit q (Z s₀) e c := by
  have T := term_in hG he
  have hY := hG.story.holds le_rfl hG.story.span
  have hq := hG.site
  have lab := hq.labels
  obtain ⟨t1, t2, t3, t4⟩ := T.site
  obtain ⟨t5, t6⟩ := T.labels
  have cr := T.cross (by rw [hk]; decide)
  have la : lam e = DynLIS.lis ((band (Z s₀) e.term.l e.term.w).map Prod.snd) := by unfold lam; rw [T.pts]
  have big : q.M * q.quota ≤ lam e := by
    have h1 := (T.high hk).1
    rw [← lis_strip hY (t1.trans t4) t5 t6, ← la] at h1
    exact_mod_cast h1
  have M1 := hq.bins.1
  refine ⟨ht, ⟨⟨t1, cr⟩, t2, by omega⟩, T.pts, fun P hP h0 => ?_, fun l h => ?_, hc.le, ⟨by have := hq.scale_le; omega, (Nat.le_mul_of_pos_left _ (by omega)).trans big, ?_, ?_⟩⟩
  · have := mem_full hP h0
    rw [← build_lays K q s₀ e, ← hb] at this
    obtain ⟨l, h1, h2⟩ := List.mem_map.1 this
    exact ⟨l, h1, h2⟩
  · have L := hl l h
    rw [ht] at L
    refine ⟨⟨L.rim, fun p p' h1 h2 h3 => ?_, L.some, L.few⟩, by rw [la, T.pts]; exact L.thin⟩
    have a := (BelowHalf.Piece.mark_mem (ps := l.ps) (p := p) h1 (by omega)).2
    have b := (BelowHalf.Piece.mark_mem (ps := l.ps) (p := p') (by omega) h3).2
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 a
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 b
    have := List.pairwise_iff_getElem.1 L.strict p.toNat p'.toNat a1 b1 (by omega)
    rw [a2, b2] at this
    exact this.2
  · unfold lam; exact (DynLIS.lis_le_length _).trans (by rw [List.length_map])
  · rw [T.pts]; exact List.length_filter_le _ _

end RangeLIS.Curve.Few
