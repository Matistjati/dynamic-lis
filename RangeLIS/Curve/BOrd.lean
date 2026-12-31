import RangeLIS.Curve.BStory
import RangeLIS.Curve.SPatchGood

/-!
# B4, an ordinary term: the invariant, the birth, one event

**Paper:** `lem:small`, `lem:small-lists`.

`Cuts t Y Y' up D`: the stored mask `D` of an event from the points `Y` to `Y'` says on which pairs of the term the score changes, with the ends that S4 wants.
**`OrdIs`**: the log follows the events on the span (`Track`); each version belongs to the points of its date; each event has its mask.
`ord_build`, `ord_event`, `ord_rest`: it is true at the birth, `≲ 1 + m`, and stays true, `≲ S` for an event.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band sorted_band mem_band strip)
open RangeLIS.BelowHalf.Piece (Spot Turns Keep winOf winOf_holds winOf_covers winOf_pts rects rectOf rects_spec short_cover grew_of maskS top' low' edit_low top_holds step_of mask_reads score_band)
open RangeLIS.BelowHalf.Store (Mask MaskGood maskGood)
open RangeLIS.BelowHalf.Meet (Mat)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PM : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ} {t : Term}

/-- **The mask `D` of an event** that leads from `Y` to `Y'`. -/
structure Cuts (q : Site) (t : Term) (Y Y' : List Point) (up : Bool) (D : Mask) (κ : ℕ) : Prop where
  good : ∀ turn, (cutPatch turn up D).Good t.v t.w κ
  value : ∀ x j, (boxOf t).Has x j → onF (fun x j => x ≤ j) (fun x j => trans Y' q.a q.b x j - trans Y q.a q.b x j) x j =
    if ((cutPatch false up D).lo j).val ≤ x ∧ x ≤ ((cutPatch false up D).hi j).val then BelowHalf.Dual.sign up else 0

theorem Cuts.mono {Y Y' : List Point} {up : Bool} {D : Mask} {κ κ' : ℕ} (h : Cuts q t Y Y' up D κ) (hκ : κ ≤ κ') : Cuts q t Y Y' up D κ' :=
  ⟨fun turn => ⟨(h.good turn).lo, (h.good turn).hi, (h.good turn).near, fun j a b => ⟨((h.good turn).cost j a b).1.trans hκ, ((h.good turn).cost j a b).2.trans hκ⟩⟩, h.value⟩

/-- Only the points of the span matter. -/
theorem Cuts.congr {Y Y' W : List Point} {up : Bool} {D : Mask} {κ : ℕ} (h : Cuts q t Y Y' up D κ) (e : band Y t.l t.w = band W t.l t.w) : Cuts q t W Y' up D κ :=
  ⟨h.good, fun x j hx => by
    rw [← h.value x j hx]
    unfold onF
    split_ifs with hf
    · beta_reduce
      rw [trans_band (q := q) e hx.1.1 hx.2.2]
    · rfl⟩

/-- The rectangles of the reports give the mask. -/
theorem cuts_of (hM : MaskGood PM) (hq : q.Good) (ht : q.spot.Takes t) {Y Y' : List Point} {z : Point} {up : Bool} (h : Turns up z Y Y') (hY : q.spot.Holds Y) (hY' : q.spot.Holds Y') {bs : List DynLIS.CubeOuter.Band}
    (hb : DynLIS.CubeOuter.IsBands (winOf t 0) (if up then band Y t.l t.w else band Y' t.l t.w) (if up then band Y' t.l t.w else band Y t.l t.w) q.a q.b bs) :
    let rs := (rects (fun k b => return rectOf t z.2 k b) 0 bs).val; let M := Mask.build q.n t.l t.h t.v t.w rs
    Cuts q t Y Y' up M.val (PM.unit q.n 0) ∧ M.cost ≤ PM.unit q.n 0 * (bs.length + 1) := by
  have hh := hq.labels
  have cov := short_cover h hY hY' hb
  obtain ⟨r1, r2, -⟩ := rects_spec (rectOf t z.2) bs 0
  have S := step_of ht h hY hY'
  have box : BelowHalf.Ord.Box (maskS q.spot t (top' up Y Y') z) := by cases up <;> exact S.box
  have t1 := ht.low; have t2 : t.w ≤ q.n := ht.top; have t3 := ht.right; have t4 := ht.left; have t5 := ht.mark; have t6 := ht.site
  obtain ⟨m1, m2⟩ := mask_reads hM (n := q.n) (R := t.l) (R' := t.h) (L := t.v) (L' := t.w) (rs := (rects (fun k b => return rectOf t z.2 k b) 0 bs).val) (by omega) t6 (by omega)
    (by omega) t5 t2 (fun r hr => by
      obtain ⟨⟨k, b, -, e⟩, -⟩ := (r1 r).1 hr
      cases e
      exact ⟨⟨le_max_left _ _, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩) box cov le_rfl
  intro rs M
  obtain ⟨_, L₁, U₁, a, b, dr⟩ := m1
  classical
  have val : ∀ turn j, t.v ≤ j → j ≤ t.w → ((cutPatch turn up M.val).lo j).val = a j ∧ ((cutPatch turn up M.val).hi j).val = b j - 1 ∧ ((cutPatch turn up M.val).lo j).cost ≤ PM.unit q.n 0 ∧
      ((cutPatch turn up M.val).hi j).cost ≤ PM.unit q.n 0 := fun turn j h1 h2 => by
    obtain ⟨e1, e2⟩ := dr.ends j ⟨by omega, by omega⟩
    simp only [cutPatch, val_bind, val_pure, cost_bind, cost_pure]
    rw [e1]
    exact ⟨rfl, rfl, e2, e2⟩
  refine ⟨⟨fun turn => ⟨fun j k h1 h2 h3 => ?_, fun j k h1 h2 h3 => ?_, fun j h1 h2 => ?_, fun j h1 h2 => ⟨(val turn j h1 h2).2.2.1, (val turn j h1 h2).2.2.2⟩⟩, fun x j hx => ?_⟩,
    m2.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · rw [(val turn j h1 (h2.trans h3)).1, (val turn k (h1.trans h2) h3).1]; exact dr.is_ends.lower h2
  · rw [(val turn j h1 (h2.trans h3)).2.1, (val turn k (h1.trans h2) h3).2.1]; have := dr.is_ends.upper h2; omega
  · rw [(val turn j h1 h2).1, (val turn j h1 h2).2.1]; have := dr.is_ends.le j; omega
  · obtain ⟨⟨x1, x2⟩, j1, j2⟩ := hx
    change t.l ≤ x at x1; change x ≤ t.h at x2; change t.v ≤ j at j1; change j ≤ t.w at j2
    rw [(val false j j1 j2).1, (val false j j1 j2).2.1]
    have mem : (a j ≤ x ∧ x ≤ b j - 1) ↔ maskS q.spot t (top' up Y Y') z x j := by rw [dr.is_ends.mem j x]; omega
    rw [if_congr mem rfl rfl]
    unfold onF
    by_cases hxj : x ≤ j
    · have ok : (q.spot.matS Y t).ok x j := ⟨⟨⟨x1, x2⟩, j1, j2⟩, hq.slab.1, hxj⟩
      have ok' : (q.spot.matS Y' t).ok x j := ⟨⟨⟨x1, x2⟩, j1, j2⟩, hq.slab.1, hxj⟩
      have e : ∀ W : List Point, trans W q.a q.b x j = (q.spot.matS W t).val x j := fun W => if_pos hxj
      rw [if_pos hxj]
      beta_reduce
      rw [e, e]
      by_cases hm : maskS q.spot t (top' up Y Y') z x j
      · rw [if_pos hm]
        cases up with
        | true => have := S.gain x j hm; simp only [BelowHalf.Dual.sign, if_true]; omega
        | false => have := S.gain x j hm; simp only [BelowHalf.Dual.sign, Bool.false_eq_true, if_false]; omega
      · rw [if_neg hm]
        cases up with
        | true => have := S.same x j ok hm; omega
        | false => have := S.same x j ok' hm; omega
    · rw [if_neg hxj, if_neg fun hm => hxj ?_]
      have hW := (top_holds (up := up) hY hY').sorted
      obtain ⟨d1, d2⟩ := WaveLIS.changed_dom hW hm.2
      have d3 : x < z.2 := d1.2
      have d4 : z.2 ≤ j := d2.2
      omega

/-! ### The invariant -/

/-- **An ordinary term until the date `now`.** -/
structure OrdIs (V : Keep σs σl) (q : Site) (o : Ordi σs) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now κ : ℕ) (date : ℕ → ℕ) (ver : ℕ → OrdVer σs) : Prop where
  track : Track q.n o.log (evT o.t act) s₀ now date ver
  state : ∀ i ≤ o.log.size, ∃ a ≤ i, V.shorts q.spot (ver i).st (winOf o.t 0) (band (Z (date i)) o.t.l o.t.w) a
  cuts : ∀ i < o.log.size, ∃ D, (ver (i + 1)).cut = some D ∧ Cuts q o.t (Z (date i)) (Z (date (i + 1))) (ver (i + 1)).up D κ

/-- The scores of the version are those of the date. -/
theorem OrdIs.quiet {o : Ordi σs} {κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → OrdVer σs} {last : ℕ} (h : OrdIs V q o Z act s₀ now κ date ver) (hs : Story q Z act s₀ last) (hl : now ≤ last) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) :
    band (Z s) o.t.l o.t.w = band (Z (date (evs (evT o.t act) s₀ s))) o.t.l o.t.w := by
  obtain ⟨a, b, c, -⟩ := h.track.quiet h1 h2
  exact hs.quiet a b (h2.trans hl) c

theorem OrdIs.rest {o : Ordi σs} {κ : ℕ} {date : ℕ → ℕ} {ver : ℕ → OrdVer σs} (h : OrdIs V q o Z act s₀ now κ date ver) (h0 : evT o.t act now = 0) : OrdIs V q o Z act s₀ (now + 1) κ date ver :=
  ⟨h.track.keep h0, h.state, h.cuts⟩

theorem lis_strip {Y : List Point} (hY : q.spot.Holds Y) (ht : t.l ≤ t.w) (h1 : q.d ≤ t.l) (h2 : t.w ≤ q.e) : (DynLIS.lis ((band Y t.l t.w).map Prod.snd) : ℤ) = strip Y q.a q.b t.l t.w := by
  have _ := h1; have _ := h2; have _ := ht
  unfold strip score
  congr 3
  unfold band
  refine List.filter_congr fun z hz => ?_
  have := (hY.inside z hz).1
  change q.a < z.1 ∧ z.1 ≤ q.b at this
  simp only [WaveLIS.interior, decide_eq_decide]
  omega

/-! ### The birth and one event -/

/-- The most work of an ordinary term, in units: the short transfer, the masks, the log. -/
def ordPrice (PS PM : Price) : {P : Price // ∀ n, 1 ≤ P.unit n 0 ∧ PS.unit n 0 + (Log.price₂.1).unit n 0 + 2 ≤ P.unit n 0 ∧ PM.unit n 0 ≤ P.unit n 0 ∧
    (PS.unit n 0 + 1 + PM.unit n 0) * (PS.unit n 0 + 1) + 2 * (Log.price₂.1).unit n 0 + 2 ≤ P.unit n 0} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => (PS.unit n 0 + (Log.price₂.1).unit n 0 + 2) + PM.unit n 0 + ((PS.unit n 0 + 1 + PM.unit n 0) * (PS.unit n 0 + 1) + 2 * (Log.price₂.1).unit n 0 + 2) := by cheap
  exact ⟨Q, fun n => by have := hQ n 0; beta_reduce at this; exact ⟨by omega, by omega, by omega, by omega⟩⟩

/-- **The birth of an ordinary term**, `≲ 1 + m`. -/
theorem ord_build (hK : Quick K V PL PS) (hG : Given q Z act s₀ now) {e : Item} (he : TermIn q (Z s₀) e) (hk : e.term.kind ≠ .high) (PM : Price) : let r := ordBuildT K q s₀ e
    r.val.t = e.term ∧ (∃ date ver, OrdIs V q r.val Z act s₀ s₀ (PM.unit q.n 0) date ver) ∧ r.cost ≤ (ordPrice PS PM).1.unit q.n 0 * (e.pts.length + 1) := by
  have hq := hG.site
  have hh := hG.story.holds le_rfl hG.story.span
  have hw : e.term.l ≤ e.term.w := he.site.1.trans he.site.2.2.2
  have low : DynLIS.lis (e.pts.map Prod.snd) ≤ 800 * q.S := by
    have S1 := hq.quota_le.2
    match hk' : e.term.kind with
    | .leaf => exact ((DynLIS.lis_le_length _).trans (by rw [List.length_map]; exact (he.leaf hk').1)).trans (Nat.le_mul_of_pos_left _ (by decide))
    | .low =>
      have h1 := he.low hk'
      have h2 := lis_strip hh hw he.labels.1 he.labels.2
      rw [← he.pts] at h2
      omega
    | .high => exact absurd hk' hk
  have pts : Pts e.pts q.a q.b e.term.l e.term.w := by
    rw [he.pts]
    exact ⟨sorted_band hh.sorted _ _, hh.heights.sublist (List.filter_sublist.map _), fun c hc => let m := mem_band.1 hc; ⟨(hh.inside c m.1).1, m.2⟩⟩
  have len : e.pts.length ≤ q.n := by rw [he.pts]; exact (List.length_filter_le _ _).trans hh.size
  have fit : ∀ z ∈ e.pts, DynLIS.CubeBlock.Fit q.n z.2 := fun z hz => by
    have := (pts.inside z hz).2; have := he.labels; have := hq.labels; exact ⟨by omega, by omega⟩
  have w := winOf_pts hh e.term 0
  rw [← he.pts] at w
  have S := (hK.shorts q.spot hq.spot.scale.1).2.1 (winOf e.term 0) e.pts pts.sorted ⟨hq.slab.1, hq.slab.2, fun z hz _ _ => fit z hz⟩ rfl (by rw [w]; exact len) (by
    unfold DynLIS.CubeBlock.Low; rw [w]; change _ ≤ 800 * (q.S * 2 ^ 0); rwa [pow_zero, Nat.mul_one])
  rw [w] at S
  have C := hK.quick q e.term e.pts hq pts he.labels.1 hw he.labels.2 len low
  obtain ⟨L1, L2, L3⟩ := (Log.price₂.2 (OrdVer σs) q.n).1 s₀ ⟨((K.shorts q.spot).build (winOf e.term 0) e.pts).val, true, none⟩ (fun i => s₀ + i) (fun _ => ⟨((K.shorts q.spot).build (winOf e.term 0) e.pts).val, true, none⟩)
    (fun a b h => Nat.add_lt_add_left h _) rfl rfl
  simp only [ordBuildT, val_bind, val_pure, cost_bind, cost_pure]
  refine ⟨trivial, ⟨_, _, Track.start L1 rfl L2, fun i hi => ⟨0, Nat.zero_le _, ?_⟩, fun i hi => absurd hi (by rw [L2]; omega)⟩, ?_⟩
  · have hi' : i = 0 := by rw [L2] at hi; omega
    subst hi'
    change V.shorts q.spot _ _ (band (Z (s₀ + 0)) _ _) 0
    rw [Nat.add_zero, ← he.pts]
    exact S.1
  · have p := ((ordPrice PS PM).2 q.n).2.1
    calc _ ≤ (PS.unit q.n 0 + (Log.price₂.1).unit q.n 0 + 2) * (e.pts.length + 1) := by
          have : (Log.price₂.1).unit q.n 0 ≤ (Log.price₂.1).unit q.n 0 * (e.pts.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have e1 : (PS.unit q.n 0 + (Log.price₂.1).unit q.n 0 + 2) * (e.pts.length + 1) = PS.unit q.n 0 * (e.pts.length + 1) + (Log.price₂.1).unit q.n 0 * (e.pts.length + 1) + 2 * (e.pts.length + 1) := by ring
          omega
      _ ≤ _ := Nat.mul_le_mul_right _ p

end RangeLIS.Curve.Little
