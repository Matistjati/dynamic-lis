import RangeLIS.Curve.ERightFrom

/-!
# E3, first change: the selectors of one high cell, from its birth, through its events

**Paper:** `lem:right`.

`CellIs … now c E w`: at the date `now` the cell `c` of B4 and its selectors `E` are right, and all events of `E` so far have cost `w` together (without the log).

* **`cell_start`**: at the birth, `≲ 1 + m`, `w = 0`.
* `cell_rest`: a date without an event on the span; **`cell_next`**: an event.
* `cell_bound`: `w ≲ S N` for `N` events on the span.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (band layersS layersS_spec layersS_cost sorted_band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Selector SelectorGood)
open DynLIS.CubeOuter (Price lg)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS P PE PF PR : Price} {q : Site} {e : Item} {c : High σl} {E : Fast} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now last w : ℕ}

/-- **A high cell with its selectors at the date `now`.** -/
structure CellIs (K : Kit σs σl) (V : Keep σs σl) (q : Site) (e : Item) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ κ now : ℕ) (c : High σl) (E : Fast) (w : ℕ) : Prop where
  fit : Fit q (Z s₀) e c
  is : ∃ k date ver sel, Little.HighIs K V q c Z act s₀ now k κ date ver ∧ FastIs K q e c E act s₀ now date ver sel ∧
    w = ∑ i ∈ Finset.range c.log.size, (turnsT K q c.t E.D c.lays (ver (i + 1)) (sel i)).cost

/-- The versions of a log are determined by the log. -/
theorem versions {α : Type} {n : ℕ} {L : Log α} {date date' : ℕ → ℕ} {ver ver' : ℕ → α} (h : L.Is n date ver) (h' : L.Is n date' ver') {i : ℕ} (hi : i ≤ L.size) : date' i = date i ∧ ver' i = ver i := by
  have a := (((Log.price₂.2 α n).2 L date ver h).2.1 i hi).1
  rw [(((Log.price₂.2 α n).2 L date' ver' h').2.1 i hi).1] at a
  have := Option.some.inj a
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem track_congr {α : Type} {n : ℕ} {L : Log α} {ev : ℕ → ℕ} {date date' : ℕ → ℕ} {ver ver' : ℕ → α} (h : Track n L ev s₀ now date ver) (hm : StrictMono date') (hd : ∀ i ≤ L.size, date' i = date i)
    (hv : ∀ i ≤ L.size, ver' i = ver i) : Track n L ev s₀ now date' ver' :=
  ⟨h.is.congr hm hd hv, (hd 0 (Nat.zero_le _)).trans h.zero, fun i hi s h1 h2 => by rw [hd i hi]; exact h.when i hi s h1 h2, fun i hi => by rw [hd i hi]; exact h.past i hi, h.size⟩

/-! ### The birth -/

theorem cell_start (hP : SelectorGood P) (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (PR : Price) (hG : Given q Z act s₀ now) (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high) :
    let c := (highBuildT K q s₀ e).val; let F := fastBuildT K q s₀ e c
    CellIs K V q e Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) s₀ c F.val 0 ∧
      F.cost ≤ (40 * lg q.n + 5 + 2 * Log.price₂.1.unit q.n 0 + 4 * (P.unit q.n (PL.unit q.n 0 + 1) + 1)) * (q.M * (q.ws.length + 1)) * (e.pts.length + 1) := by
  intro c F
  obtain ⟨h1, ⟨k, date, ver, H⟩, -⟩ := high_build hK hE hF PR hG he hk
  have T := fit_of (K := K) hG he hk (c := c) h1 rfl H.count H.lays
  have hq := hG.site
  have hs0 := hG.story.mono le_rfl hG.story.span
  have hY := hG.story.holds le_rfl hG.story.span
  have hS : Sorted e.pts := by rw [T.pts]; exact sorted_band hY.sorted _ _
  have size0 : c.log.size = 0 := by have := H.track.size; rw [evs_self] at this; exact this
  obtain ⟨-, -, ⟨t2, t3⟩, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log date ver H.track.is
  change c.log.top.val = _ at t2; change c.log.top.cost ≤ _ at t3
  rw [size0] at t2
  set D := (lam e + q.S - 1) / q.S with hD
  set l := startsT K q e.term D c.lays (ver 0) with hl
  obtain ⟨L1, L2, L3⟩ := (Log.price₂.2 (List Selector) q.n).1 s₀ l.val date (fun _ => l.val) H.track.is.mono H.track.zero rfl
  have v : F.val = ⟨D, (Log.start q.n s₀ l.val).val⟩ := by
    simp only [F, fastBuildT, val_bind, val_pure, t2, Option.getD_some, (layersS_spec (B := q.M) hS q.ws).1]; rfl
  have cost : F.cost = (layersS q.M q.ws e.pts).cost + (c.log.top.cost + (l.cost + ((Log.start q.n s₀ l.val).cost + 0))) := by
    simp only [F, fastBuildT, cost_bind, cost_pure, t2, Option.getD_some, (layersS_spec (B := q.M) hS q.ws).1]; rfl
  have Fs : FastIs K q e c F.val act s₀ s₀ date ver fun _ => l.val := by
    rw [v]
    exact ⟨rfl, Track.start L1 H.track.zero L2, by rw [T.term], fun i hi => absurd hi (by rw [size0]; exact Nat.not_lt_zero _)⟩
  refine ⟨⟨T, k, date, ver, _, H, Fs, by rw [size0]; rfl⟩, ?_⟩
  have b := cell_birth hP hK.toImported hq hs0 (by rw [evs_self]; exact Nat.zero_le _) T hY.size hG.lasts.small (high_is H hs0 le_rfl) Fs
  rw [T.term, v] at b
  change l.cost ≤ _ at b
  have a := layersS_cost (B := q.M) (Z := e.pts) (T.scale.2.2.2.trans hY.size) q.ws
  rw [cost]
  generalize P.unit q.n (PL.unit q.n 0 + 1) + 1 = u at *
  generalize Log.price₂.1.unit q.n 0 = g at *
  have a' := a
  have pos : 1 ≤ e.pts.length + 1 := Nat.le_add_left _ _
  generalize e.pts.length + 1 = m at *
  have M1 : 1 ≤ q.M := by have := hq.bins; omega
  have w1 : m ≤ q.M * (q.ws.length + 1) * m := Nat.le_mul_of_pos_left _ (Nat.mul_pos M1 (Nat.succ_pos _))
  have w2 : q.ws.length * m ≤ q.M * (q.ws.length + 1) * m := Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ M1))
  have e1 : (40 * lg q.n + 5 * q.ws.length) * m = 40 * lg q.n * m + 5 * (q.ws.length * m) := by ring
  have e2 : u * (4 * (q.M * (q.ws.length + 1))) * m = 4 * u * (q.M * (q.ws.length + 1) * m) := by ring
  have e3 : (40 * lg q.n + 5 + 2 * g + 4 * u) * (q.M * (q.ws.length + 1)) * m = 40 * lg q.n * (q.M * (q.ws.length + 1) * m) + 5 * (q.M * (q.ws.length + 1) * m) + 2 * g * (q.M * (q.ws.length + 1) * m) + 4 * u * (q.M * (q.ws.length + 1) * m) := by ring
  have a' : (layersS q.M q.ws e.pts).cost ≤ 40 * lg q.n * m + 5 * (q.ws.length * m) := a'.trans e1.le
  rw [e2] at b; rw [e3]
  generalize q.M * (q.ws.length + 1) * m = A at *
  have c1 := Nat.mul_le_mul_left (40 * lg q.n) w1
  have c2 : 2 * g ≤ 2 * g * A := Nat.le_mul_of_pos_right _ (pos.trans w1)
  omega

/-! ### A date without an event on the span -/

theorem cell_rest {κ : ℕ} (h : CellIs K V q e Z act s₀ κ now c E w) (h0 : evT e.term act now = 0) : CellIs K V q e Z act s₀ κ (now + 1) c E w := by
  obtain ⟨T, k, date, ver, sel, H, F, hw⟩ := h
  rw [← T.term] at h0
  exact ⟨T, k, date, ver, sel, H.rest h0, ⟨F.D, F.track.keep h0, F.first, F.next⟩, hw⟩

/-! ### An event -/

theorem cell_next (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hR : RectGood PR) (hG : Given q Z act s₀ last) (he : e ∈ (partOf q (Z s₀)).entries) (hn : now < last)
    (h : CellIs K V q e Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) now c E w) {a : Bool × Point} (ha : act now = some a) (hs : e.term.Sees a.2.2) :
    let c' := (highEventT K q (now + 1) a.1 a.2 c).val; let F := fastEventT K q (now + 1) c' E
    ∃ w', CellIs K V q e Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) (now + 1) c' F.val (w + w') ∧ F.cost ≤ 3 * Log.price₂.1.unit q.n 0 + w' := by
  intro c' F
  obtain ⟨T, k, date, ver, sel, H, Fs, hw⟩ := h
  have hq := hG.site
  have tk : q.spot.Takes c.t := by rw [T.term]; exact (term_in hG he).takes hq
  have hs' : c.t.Sees a.2.2 := by rw [T.term]; exact hs
  have h1 : evT c.t act now = 1 := evT_eq_one.2 ⟨a, ha, hs'⟩
  obtain ⟨⟨e1, e2⟩, ⟨date', ver', H'⟩, -⟩ := high_event hK hE PF hR hG tk hn H ha hs'
  change c'.t = c.t at e1; change c'.lays = c.lays at e2
  have T' : Fit q (Z s₀) e c' := ⟨e1.trans T.term, T.room, T.pts, by rw [e2]; exact T.all, by rw [e2]; exact T.layer, by rw [e2]; exact T.few, T.scale⟩
  -- the numbers of versions
  have n1 : c'.log.size = c.log.size + 1 := by
    rw [H'.track.size, e1, evs_succ _ H.track.le, h1, ← H.track.size]
  have n2 : E.log.size = c.log.size := by rw [Fs.track.size, H.track.size]
  obtain ⟨f1, f2⟩ := H.track.few hq (hG.life c.t le_rfl H.track.le hn.le)
  -- the old versions stay
  have all : ∀ i ≤ c'.log.size, date' i = nextDate c.log date (now + 1) i ∧ (i ≤ c.log.size → ver' i = ver i) := by
    obtain ⟨-, -, ⟨t2, -⟩, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c.log date ver H.track.is
    set x := (laysEventT K q c.t a.1 a.2 c.lays (ver c.log.size)).val with hx
    have v : c'.log = (c.log.push (now + 1) x).val := by simp only [c', highEventT, val_bind, t2, val_pure]; rfl
    have L1 := H.track.is.congr (ver' := fun i => if i ≤ c.log.size then ver i else x) (next_mono H.track) (fun i hi => if_pos hi) (fun i hi => if_pos hi)
    have new : nextDate c.log date (now + 1) (c.log.size + 1) = now + 1 := by unfold nextDate; rw [if_neg (by omega)]; omega
    obtain ⟨q1, q2, -⟩ := ((Log.price₂.2 (List (LayVer σl)) q.n).2 c.log _ _ L1).1 (now + 1) x f2 new (if_neg (by omega))
    rw [← v] at q1
    intro i hi
    obtain ⟨g1, g2⟩ := versions q1 H'.track.is (i := i) hi
    exact ⟨g1, fun hi => g2.trans (if_pos hi)⟩
  -- the selectors
  obtain ⟨-, -, ⟨t2, t3⟩, -⟩ := (Log.price₂.2 (List (LayVer σl)) q.n).2 c'.log date' ver' H'.track.is
  obtain ⟨-, -, ⟨s2, s3⟩, -⟩ := (Log.price₂.2 (List Selector) q.n).2 E.log date sel Fs.track.is
  set y := turnsT K q c'.t E.D c'.lays (ver' c'.log.size) (sel E.log.size) with hy
  have L1 := Fs.track.is.congr (ver' := fun i => if i ≤ E.log.size then sel i else y.val) (next_mono Fs.track) (fun i hi => if_pos hi) (fun i hi => if_pos hi)
  have new : nextDate E.log date (now + 1) (E.log.size + 1) = now + 1 := by unfold nextDate; rw [if_neg (by omega)]; omega
  obtain ⟨q1, q2, q3⟩ := ((Log.price₂.2 (List Selector) q.n).2 E.log _ _ L1).1 (now + 1) y.val (by omega) new (if_neg (by omega))
  have v : F.val = ⟨E.D, (E.log.push (now + 1) y.val).val⟩ := by simp only [F, fastEventT, val_bind, t2, s2, val_pure, Option.getD_some]; rfl
  have cost : F.cost = c'.log.top.cost + (E.log.top.cost + (y.cost + ((E.log.push (now + 1) y.val).cost + 0))) := by simp only [F, fastEventT, cost_bind, t2, s2, cost_pure, Option.getD_some]; rfl
  have K1 := Fs.track.push h1 q2 q1
  have n3 : (E.log.push (now + 1) y.val).val.size = c'.log.size := by rw [q2, n1, n2]
  have nd : nextDate E.log date (now + 1) = nextDate c.log date (now + 1) := by funext i; unfold nextDate; rw [n2]
  have K2 := track_congr (date' := date') (ver' := fun i => if i ≤ E.log.size then sel i else y.val) K1 H'.track.is.mono (fun i hi => by rw [nd]; exact (all i (by omega)).1) fun i hi => rfl
  have Fs' : FastIs K q e c' F.val act s₀ (now + 1) date' ver' fun i => if i ≤ E.log.size then sel i else y.val := by
    rw [v]
    refine ⟨Fs.D, by rw [e1]; exact K2, ?_, fun i hi => ?_⟩
    · beta_reduce
      rw [if_pos (Nat.zero_le _), Fs.first, (all 0 (Nat.zero_le _)).2 (Nat.zero_le _), e1, e2]
    · beta_reduce
      rcases Nat.lt_or_ge i c.log.size with g | g
      · rw [if_pos (by omega), if_pos (by omega), Fs.next i g, (all (i + 1) (by omega)).2 (by omega), e1, e2]
      · obtain rfl : i = c.log.size := by omega
        rw [if_neg (by omega), if_pos (by omega), hy, n1, n2]
  refine ⟨y.cost, ⟨T', k, date', ver', _, H', Fs', ?_⟩, by rw [cost]; omega⟩
  have eD : F.val.D = E.D := by rw [v]
  rw [n1, Finset.sum_range_succ, eD, if_pos (by omega), hw, hy, n1, n2]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [if_pos (by omega), (all (i + 1) (by omega)).2 (by omega), e1, e2]

/-- **All events of the selectors of the cell so far**: `≲ S` for each event on the span. -/
theorem cell_bound (hP : SelectorGood P) (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hn : now ≤ last) {κ : ℕ} (h : CellIs K V q e Z act s₀ κ now c E w) :
    w ≤ (P.unit q.n (PL.unit q.n 0 + 1) + 1) * (12 * (q.M * (q.ws.length + 1))) * q.S * evs (evT e.term act) s₀ now := by
  obtain ⟨T, k, date, ver, sel, H, F, hw⟩ := h
  have h0 := H.track.le
  have hs := hG.story.mono h0 hn
  rw [hw, ← T.term, ← H.track.size]
  exact cell_work hP hK.toImported hG.site hs ((evs_mono _ h0 hn).trans hG.lasts.few) T (hG.story.holds le_rfl hG.story.span).size hG.lasts.small (high_is H hs le_rfl) F

/-- **The questions to the cell.** -/
theorem cell_clause (hP : SelectorGood P) (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hn : now ≤ last) {κ : ℕ} (h : CellIs K V q e Z act s₀ κ now c E w) (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high)
    {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) {x j : ℤ} (hx : e.term.Has x j) {y : ℕ} (hy : (Z s₀).length ≤ q.S * y ^ 2) : c.lays.length ≤ q.ws.length ∧
      Rates.Layered (List.range' 0 c.lays.length) (pivots c.lays x j) (firsts q c.lays (Z s)) (seconds q c.lays (Z s)) x j (Story.T q Z s x j) ∧
      ∀ γ < c.lays.length, Rates.Largest (fun p => p ∈ pivots c.lays x j γ) (fun p => firsts q c.lays (Z s) γ x p + seconds q c.lays (Z s) γ p j) (E.nearT K q c s γ x j).val ∧
        (E.nearT K q c s γ x j).cost ≤ (2 * Log.price₂.1.unit q.n 0 + 3 + 2 * P.unit q.n (PL.unit q.n 0 + 1)) * (q.M * (q.ws.length + 1)) * (1 + y) := by
  obtain ⟨T, k, date, ver, sel, H, F, -⟩ := h
  have h0 := H.track.le
  have hs := hG.story.mono h0 hn
  have hY := hG.story.holds le_rfl hG.story.span
  have hl := (evs_mono (evAll act) h0 hn).trans hG.lasts.few
  have hx' : c.t.Has x j := by rw [T.term]; exact hx
  refine ⟨T.few, cell_layered hG.site T (hs.holds h1 h2).sorted hx (hit_of hG he hk (by rw [T.pts]; exact sorted_band hY.sorted _ _) h1 (h2.trans hn) hx), fun γ hγ => ?_⟩
  have g : c.lays[γ]? = some c.lays[γ] := List.getElem?_eq_getElem hγ
  have a := (cell_near hP hK.toImported hG.site hs hl T hY.size (high_is H hs le_rfl) F g h1 h2 hx').1
  refine ⟨?_, cell_ask hP hK.toImported hG.site hs hl T hY.size hG.lasts.small (high_is H hs le_rfl) F g h1 h2 hx' hy⟩
  simp only [pivots, firsts, seconds, g, Option.map_some, Option.getD_some]
  exact a.congr fun p => mem_elig.symm

end RangeLIS.Curve.Few
