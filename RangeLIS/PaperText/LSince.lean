import RangeLIS.PaperText.LHist

/-!
# From a date on, with slots in steps of one

`sinceP`: everything about the time from the date `s` to the date `t`.  `Born` rectangles of the outer partition: their points (`born_pts`), their transfers (`scoreP`), and the pivots that hit (`best_pivot`), in the slots of the text.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (layersS Entry)
open RangeLIS.BelowHalf.Frame (Ctx Born layer_marks side_pos small_R scale_le)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry}

/-- The events from the date `s` to the date `t`. -/
def evsP (C : Ctx a c) (s t : ℕ) : List Ev := ((evP C).take t).drop s

theorem evsP_split (C : Ctx a c) {s t : ℕ} (h : s ≤ t) : (evP C).take t = (evP C).take s ++ evsP C s t := by
  unfold evsP
  conv_lhs => rw [← List.take_append_drop s ((evP C).take t), List.take_take, min_eq_left h]

theorem evsP_self (C : Ctx a c) (s : ℕ) : evsP C s s = [] := by
  unfold evsP; exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)

theorem evsP_succ (C : Ctx a c) {s t : ℕ} (h : s ≤ t) (ht : t < C.zs.length) : evsP C s (t + 1) = evsP C s t ++ [evH C.zs[t]] := by
  have cut : (evP C).take (t + 1) = (evP C).take t ++ [evH C.zs[t]] := by
    unfold evP
    rw [← List.map_take, ← List.map_take, List.take_succ_eq_append_getElem ht, List.map_append]; rfl
  unfold evsP
  rw [cut, List.drop_append_of_le_length]
  rw [List.length_take, evP, List.length_map]; omega

theorem evsP_len (C : Ctx a c) {s t : ℕ} : (evsP C s t).length ≤ t - s := by unfold evsP; rw [List.length_drop, List.length_take]; omega

/-- **Everything about the time from `s` to `t`.** -/
theorem sinceP (C : Ctx a c) {s t : ℕ} (h : s ≤ t) (ht : t ≤ C.zs.length) : runEv (ptsP C s) (evsP C s t) = ptsP C t ∧ OkRun (ptsP C s) (evsP C s t) ∧
    GoodHist (chiOf C.ws) (xP C) (nY C) (ptsP C s) (evsP C s t) ∧ GoodHist (chiOf C.ws) (xP C) (nY C) (turn (xP C) (nY C) (ptsP C s)) ((evsP C s t).map (Ev.turn (xP C) (nY C))) := by
  obtain ⟨a1, a2⟩ := ptsP_run C ht
  have s1 := (ptsP_run C (h.trans ht)).1
  obtain ⟨g1, g2⟩ := hist_plain C
  have cut : evP C = (evP C).take s ++ (evsP C s t ++ (evP C).drop t) := by rw [← List.append_assoc, ← evsP_split C h, List.take_append_drop]
  rw [evsP_split C h, runEv_append, s1] at a1
  rw [evsP_split C h, okRun_append, s1] at a2
  refine ⟨a1, a2.2, ?_, ?_⟩
  · rw [cut] at g1
    have := g1.suffix.front
    rwa [s1] at this
  · rw [cut, List.map_append, List.map_append] at g2
    have := g2.suffix.front
    rwa [← turn_run, s1] at this

/-! ### Places -/

theorem half_in {p : Pt} (h : 2 ∣ p.1) (h1 : 1 ≤ p.1) (h2 : p.1 ≤ (wX C : ℕ)) : 1 ≤ (half p).1 ∧ (half p).1 ≤ (xP C : ℕ) := by
  rw [wX_two] at h2; push_cast at h2; change 1 ≤ p.1 / 2 ∧ p.1 / 2 ≤ _; omega

theorem slots_in (C : Ctx a c) (s : ℕ) : ∀ p ∈ ptsP C s, 1 ≤ p.1 ∧ p.1 ≤ (xP C : ℕ) := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
  have := (ptsF_inside C s q hq).1
  exact half_in (even_pts C s hq) this.1 this.2

theorem head_slot (C : Ctx a c) {t : ℕ} (h : t < C.zs.length) : 1 ≤ (evH C.zs[t]).c.1 ∧ (evH C.zs[t]).c.1 ≤ (xP C : ℕ) := by
  have := Below.head_slot C h
  exact half_in (even_head _) this.1 this.2

theorem xP_le (C : Ctx a c) : xP C ≤ gridN C.n := by have := C.width; unfold xP gridN; omega

/-- **`X ≤ 12·R·S²`**, with the `R` and the `S` of the text ("Since `X ≤ 12n ≤ 12RS²`"). -/
theorem xP_scale (C : Ctx a c) : ((xP C : ℕ) : ℤ) ≤ 12 * (side C.n * (side C.n ^ 4) ^ 2 : ℕ) := by
  have h1 := C.width
  have h2 : C.n ≤ side C.n ^ 9 := BelowHalf.Scale.le_pow_side C.n
  have e : side C.n * (side C.n ^ 4) ^ 2 = side C.n ^ 9 := by ring
  rw [e]; unfold xP
  exact_mod_cast (by omega : C.f.length ≤ 12 * side C.n ^ 9)

/-! ### Scores and points of a term -/

theorem trP (C : Ctx a c) (t : ℕ) (x z : ℤ) : tr (ptsF C t) 0 (wX C) x z = tr (ptsP C t) 0 (xP C) x z := by
  rw [ptsF_slid C t, wX_two]
  have := tr_slid (σ := 0) (P := ptsP C t) (a := 0) (b := xP C) (x := x) (z := z) (.inl rfl)
  rw [mul_zero] at this
  push_cast
  exact this

/-- The scores of the library are the transfers of the text. -/
theorem scoreP (C : Ctx a c) (t : ℕ) (x z : ℤ) : C.H t x z = tr (ptsP C t) 0 (xP C) x z := (score_tr C t x z).trans (by rw [trP])

/-- The points that a rectangle gets, with halved slots: those of its span, by slots. -/
theorem born_pts (h : Born C s en) : en.pts.map half = pl ((ptsP C s).filter fun p => en.term.l < p.2 ∧ p.2 ≤ en.term.w) := by
  have e := Below.born_pts h
  have ev : ∀ p ∈ en.pts, 2 ∣ p.1 := fun p hp => by rw [e, mem_pl] at hp; exact even_pts C s (mem_filter.1 hp).1
  have srt : WaveLIS.Sorted en.pts := by rw [e]; exact pl_sorted ((ptsF_one C s).slotInj.subset (filter_subset _ _))
  refine sorted_ext ?_ (pl_sorted ((ptsP_one C s).slotInj.subset (filter_subset _ _))) fun p => ?_
  · unfold WaveLIS.Sorted at srt ⊢
    rw [List.pairwise_map]
    refine srt.imp_of_mem fun {p q} hp hq h => ?_
    have a1 := ev p hp; have a2 := ev q hq
    change p.1 / 2 < q.1 / 2; omega
  · rw [List.mem_map, mem_pl, mem_filter]
    simp only [e, mem_pl, mem_filter, ptsP, mem_image]
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨q, h1, rfl⟩, h2⟩
    · rintro ⟨⟨q, h1, rfl⟩, h2⟩; exact ⟨q, ⟨h1, h2⟩, rfl⟩

/-- **The pivots of each layer satisfy the conditions of the routes**, for `R` and `S` of the text. -/
theorem row_high (h : Born C s en) (hk : en.term.kind = .high) {vs : List Pt} (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) :
    Row (side C.n) (side C.n ^ 4) (gridN C.n) en.term.l en.term.w (xP C) (vs.map half) := by
  have m := layer_marks h hk hv
  have sp := h.span
  have R1 := side_pos C.n
  obtain ⟨-, -, r3⟩ := small_R C.n
  have ev : ∀ p ∈ vs, 2 ∣ p.1 := fun p hp => by
    have := BelowHalf.layersS_spec (B := 256) (Z := en.pts) (h.view ▸ C.sorted_view ..) C.ws
    rw [this.2] at hv
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hv
    have := (BelowHalf.mem_layer.1 hp).2.1
    rw [Below.born_pts h, mem_pl] at this
    exact even_pts C s (mem_filter.1 this).1
  exact {
    one := by omega
    scale := Nat.one_le_pow _ _ R1
    size := scale_le C.pos
    width := ⟨by positivity, xP_scale C, by exact_mod_cast xP_le C⟩
    range := ⟨sp.1, sp.2.1, sp.2.2.trans (by rw [← nY_eq]; exact_mod_cast nY_le C)⟩
    few := by rw [List.length_map]; exact ⟨m.few, m.few.trans r3⟩
    order := by
      rw [List.pairwise_map]
      refine m.chain.imp_of_mem fun {p q} hp hq h => ?_
      have a1 := ev p hp; have a2 := ev q hq
      exact ⟨by change q.1 / 2 < p.1 / 2; have := h.1; omega, h.2⟩
    slot := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have a1 := (m.inn q hq).1
      rw [← wX_eq, wX_two] at a1
      push_cast at a1
      change 0 ≤ q.1 / 2 ∧ q.1 / 2 ≤ _; omega
    inside := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (m.inn q hq).2 }

/-- **The rectangle is good, so some pivot offers `T(x,z)`** (a section of an earlier version of the text, equation (high-query)). -/
theorem best_pivot (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (hE : t ≤ s + side C.n ^ 5) (ht : t ≤ C.zs.length) {x z : ℤ} (hxz : en.term.Has x z) :
    ∃ vs ∈ (layersS 256 C.ws en.pts).val.2, ∃ p ∈ vs.map half, x ≤ p.2 ∧ p.2 ≤ z ∧ offer (ptsP C t) 0 (xP C) x z p = tr (ptsP C t) 0 (xP C) x z := by
  obtain ⟨vs, hv, p, hp, h1, h2, e⟩ := Below.best_pivot h hk hs hE ht hxz
  refine ⟨vs, hv, half p, List.mem_map_of_mem hp, h1, h2, ?_⟩
  have ev : 2 ∣ p.1 := by
    have := BelowHalf.layersS_spec (B := 256) (Z := en.pts) (h.view ▸ C.sorted_view ..) C.ws
    rw [this.2] at hv
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hv
    have := (BelowHalf.mem_layer.1 hp).2.1
    rw [Below.born_pts h, mem_pl] at this
    exact even_pts C s (mem_filter.1 this).1
  rw [trP, ptsF_slid C t, wX_two, ← slid_half ev] at e
  have o := offer_slid (σ := 0) (P := ptsP C t) (a := 0) (b := xP C) (x := x) (z := z) (.inl rfl) (half p)
  rw [mul_zero] at o
  push_cast at e
  rw [← o]
  exact e

end RangeLIS.PaperText.Below.All
