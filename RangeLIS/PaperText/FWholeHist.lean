import RangeLIS.PaperText.FTimeFit
import RangeLIS.BelowHalf.HighTerm

/-!
# A run of the whole algorithm, in the words of the text

A run is fixed with good random numbers (`Frame.Ctx` of the library: the file at the start, the events, the numbers).  The library counts slots and heights in steps of two; chains, transfers and layers are the same.
`ptsF C t`: the points at the date `t`; `evs C`: the events.  `hist_good`: in both grids all high rectangles are good while they are in use, as `lem_below_history` says of the text's grid.
-/

namespace RangeLIS.PaperText.Below
open Finset
open RangeLIS.BelowHalf (Phase wide)
open RangeLIS.BelowHalf.Frame (Ctx)
open RangeLIS.BelowHalf.Odds (gridAt gridN headAt between)

variable {a c : ℕ}

/-- The event of a phase of the library. -/
def evOf (z : Phase) : Ev := ⟨z.head, z.fill⟩
/-- The random numbers as a function. -/
def chiOf (ws : List ℕ) : Fin ws.length → ℕ := fun i => ws[i]

theorem ofFn_chi (ws : List ℕ) : List.ofFn (chiOf ws) = ws := List.ofFn_getElem

/-- The last slot. -/
def wX (C : Ctx a c) : ℕ := 2 * C.f.length
/-- The last height. -/
def nY (C : Ctx a c) : ℕ := 2 * C.n
def ptsF (C : Ctx a c) (t : ℕ) : Finset Pt := (C.pts t).toFinset
def evs (C : Ctx a c) : List Ev := C.zs.map evOf

theorem wX_eq (C : Ctx a c) : ((wX C : ℕ) : ℤ) = wide C.f := by unfold wX wide; push_cast; rfl
theorem nY_eq (C : Ctx a c) : ((nY C : ℕ) : ℤ) = 2 * (C.n : ℤ) := by unfold nY; push_cast; rfl

theorem ptsF_one (C : Ctx a c) (t : ℕ) : OneEach (ptsF C t) := by
  intro p hp q hq h
  rw [ptsF, List.mem_toFinset] at hp hq
  have s : ((C.pts t).map Prod.fst).Nodup := List.pairwise_map.2 (List.Pairwise.imp (fun h => ne_of_lt h) (C.sorted t))
  rcases h with h | h
  · exact List.inj_on_of_nodup_map s hp hq h
  · exact List.inj_on_of_nodup_map (C.heights false t) hp hq h

theorem ptsF_pl (C : Ctx a c) (t : ℕ) : pl (ptsF C t) = C.pts t :=
  sorted_ext (pl_sorted (ptsF_one C t).slotInj) (C.sorted t) fun p => by rw [mem_pl, ptsF, List.mem_toFinset]

/-- One event leads from the points of a date to those of the next. -/
theorem ptsF_next (C : Ctx a c) {t : ℕ} (h : t < C.zs.length) : (evOf C.zs[t]).Ok (ptsF C t) ∧ (evOf C.zs[t]).app (ptsF C t) = ptsF C (t + 1) := by
  have hn := C.next h
  have o1 := ptsF_one C (t + 1)
  have nd : ∀ t, (C.pts t).Nodup := fun t => sorted_nodup (C.sorted t)
  unfold Ev.Ok Ev.app
  change (if C.zs[t].fill then C.zs[t].head ∉ ptsF C t ∧ OneEach (insert C.zs[t].head (ptsF C t)) else C.zs[t].head ∈ ptsF C t) ∧ (if C.zs[t].fill then insert C.zs[t].head (ptsF C t) else (ptsF C t).erase C.zs[t].head) = _
  split_ifs at hn ⊢ with hf
  · have e : ptsF C t = (ptsF C (t + 1)).erase C.zs[t].head := by
      ext p; rw [ptsF, ptsF, List.mem_toFinset, hn.2, (nd _).mem_erase_iff, mem_erase, List.mem_toFinset]
    have m : C.zs[t].head ∈ ptsF C (t + 1) := List.mem_toFinset.2 hn.1
    rw [e, insert_erase m]
    exact ⟨⟨notMem_erase _ _, o1⟩, rfl⟩
  · refine ⟨List.mem_toFinset.2 hn.1, ?_⟩
    ext p; rw [ptsF, ptsF, List.mem_toFinset, hn.2, (nd _).mem_erase_iff, mem_erase, List.mem_toFinset]

theorem evs_take (C : Ctx a c) {t : ℕ} (h : t < C.zs.length) : (evs C).take (t + 1) = (evs C).take t ++ [evOf C.zs[t]] := by
  unfold evs
  rw [← List.map_take, ← List.map_take, List.take_succ_eq_append_getElem h, List.map_append]; rfl

/-- **The true history.** -/
theorem ptsF_run (C : Ctx a c) : ∀ t ≤ C.zs.length, runEv (ptsF C 0) ((evs C).take t) = ptsF C t ∧ OkRun (ptsF C 0) ((evs C).take t)
  | 0, _ => by simp [runEv, OkRun]
  | t + 1, h => by
    obtain ⟨h1, h2⟩ := ptsF_run C t (by omega)
    obtain ⟨k1, k2⟩ := ptsF_next C (t := t) (by omega)
    rw [evs_take C (by omega), runEv_append, okRun_append, h1]
    exact ⟨k2, h2, k1, trivial⟩

theorem evs_ok (C : Ctx a c) : OkRun (ptsF C 0) (evs C) := by
  have := (ptsF_run C C.zs.length le_rfl).2
  rwa [List.take_of_length_le (by unfold evs; rw [List.length_map])] at this

/-- Both grids at a date. -/
theorem ptsAt_pl (C : Ctx a c) (g : Bool) {t : ℕ} (h : t ≤ C.zs.length) : pl (ptsAt (wX C) (nY C) (ptsF C 0) (evs C) g t) = gridAt C.n C.f C.zs g t ∧ OneEach (ptsAt (wX C) (nY C) (ptsF C 0) (evs C) g t) := by
  unfold ptsAt
  rw [(ptsF_run C t h).1]
  cases g
  · exact ⟨ptsF_pl C t, ptsF_one C t⟩
  · have o := turn_one (X := wX C) (n := nY C) (ptsF_one C t)
    refine ⟨sorted_ext (pl_sorted o.slotInj) (BelowHalf.Odds.sorted_gridAt C.n C.f C.zs true t) fun p => ?_, o⟩
    change p ∈ pl (turn (wX C) (nY C) (ptsF C t)) ↔ p ∈ BelowHalf.turn (wide C.f) (2 * C.n) (C.pts t)
    rw [mem_pl, ← wX_eq, ← nY_eq, BelowHalf.turn, List.mem_reverse, List.mem_map, turn, mem_image]
    simp only [ptsF, List.mem_toFinset]
    rfl

/-- The points of a box. -/
theorem box_pl {P : Finset Pt} (hP : SlotInj P) (a b x z : ℤ) : BelowHalf.Odds.span (pl P) a b x z = pl (span P a b x z) := by
  refine sorted_ext ((pl_sorted hP).filter _) (pl_sorted (btw_inj hP _ _)) fun c => ?_
  rw [show BelowHalf.Odds.span (pl P) a b x z = (pl P).filter (WaveLIS.interior (a, x) (b, z)) from rfl, List.mem_filter, mem_pl, mem_pl, span, mem_btw]
  refine and_congr_right fun _ => ?_
  simp only [WaveLIS.interior, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem height_tr {P : Finset Pt} (hP : SlotInj P) (a b x z : ℤ) : BelowHalf.Odds.height (BelowHalf.Odds.span (pl P) a b x z) = tr P a b x z := by
  rw [box_pl hP]; exact lis_span hP

/-- The events between two dates in a box. -/
theorem between_len (C : Ctx a c) (g : Bool) (s t : ℕ) (a b x z : ℤ) : (between C.n C.f C.zs g s t (a, x) (b, z)).length = ((evsAt (wX C) (nY C) (evs C) g s t).filter fun e => decide (e.InBox a b x z)).length := by
  have key : ∀ l : List Phase, (l.filter fun z' => WaveLIS.interior (a, x) (b, z) (headAt C.n C.f g z')).length =
      ((if g then (l.map evOf).map (Ev.turn (wX C) (nY C)) else l.map evOf).filter fun e => decide (e.InBox a b x z)).length := fun l => by
    cases g
    · simp only [Bool.false_eq_true, ite_false, List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun w _ => ?_)
      simp only [WaveLIS.interior, Ev.InBox, Function.comp, evOf, headAt, Bool.false_eq_true, ite_false]
      exact decide_eq_decide.2 ⟨fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩⟩
    · simp only [ite_true, List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun w _ => ?_)
      simp only [WaveLIS.interior, Function.comp, evOf, headAt, ite_true, BelowHalf.turnP, ← wX_eq, ← nY_eq]
      exact decide_eq_decide.2 ⟨fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩⟩
  unfold between evsAt evs
  rw [key]
  cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.map_take, List.map_drop]

/-- **"All pairs" for this run**: in both grids, all high rectangles are good while they are in use. -/
theorem hist_good (C : Ctx a c) : GoodHist (chiOf C.ws) (wX C) (nY C) (ptsF C 0) (evs C) ∧
    GoodHist (chiOf C.ws) (wX C) (nY C) (turn (wX C) (nY C) (ptsF C 0)) ((evs C).map (Ev.turn (wX C) (nY C))) := by
  refine goodHist_of_use fun u hu => good_of_cases (evs_ok C) (ptsF_one C 0) _ ?_ u hu
  rintro ⟨⟨⟨g, d₀, d⟩, ⟨a, b⟩, ⟨x₁, z₂, x, z⟩⟩, hc, ok, fail⟩
  simp only [cases, mem_product, mem_univ, mem_range, mem_Icc, true_and] at hc
  have le : (evs C).length = C.zs.length := List.length_map _
  have w1 := C.wide_lt
  have w2 : ((nY C : ℕ) : ℤ) < gridN C.n := by unfold nY gridN; push_cast; omega
  rw [← wX_eq] at w1
  rw [le] at hc
  obtain ⟨p1, o1⟩ := ptsAt_pl C g (t := d₀) (by omega)
  obtain ⟨p2, o2⟩ := ptsAt_pl C g (t := d) (by omega)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := ok
  have eH := height_tr o1.slotInj a b x₁ z₂
  have eT := strip_tr o1.slotInj a b x z
  rw [p1] at eH eT
  refine C.good g d₀ d (by omega) (by omega) a b x₁ z₂ x z ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨k8, k10, ?_, ?_, ?_⟩ ?_
  · rw [eH]; exact k6
  · rw [eH, eT]; push_cast; omega
  · exact ⟨_, BelowHalf.Odds.apart_dates C.legal g k1 _ _, by rw [between_len, eH]; exact k7⟩
  · change C.ws.length ≤ 4 * misses (chiOf C.ws) _ _ a b x₁ z₂ x z at fail
    unfold BelowHalf.Odds.Fails
    refine fail.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
    have h := length_filter_ofFn (chiOf C.ws) id fun w => ¬ BelowHalf.Attains (gridAt C.n C.f C.zs g d) a b (BelowHalf.Odds.drawn 256 (BelowHalf.Odds.span (gridAt C.n C.f C.zs g d₀) a b x₁ z₂) w) x z
    rw [List.map_id, ofFn_chi] at h
    rw [h]
    unfold misses
    refine congrArg Finset.card (filter_congr fun q _ => not_congr ?_)
    rw [← p2]
    refine (attains_iff o2.slotInj fun p => ?_).symm
    unfold BelowHalf.Odds.drawn layer
    rw [eH, ← p1, box_pl o1.slotInj]
    exact layer_mem o1.slotInj _

/-! ### From a date on -/

theorem GoodHist.suffix {Q : ℕ} {χ : Fin Q → ℕ} {X n : ℕ} {P : Finset Pt} {es es' : List Ev} (h : GoodHist χ X n P (es ++ es')) : GoodHist χ X n (runEv P es) es' := by
  intro p q r e a b xm xp Pm V h1 h2 h3 h4 h5 h6 h7 h8
  have := h (es ++ p) q r (by rw [e]; simp) a b xm xp Pm V h1 h2 h3 h4 h5 h6 h7 h8
  rwa [runEv_append, List.append_assoc, runEv_append] at this

theorem GoodHist.front {Q : ℕ} {χ : Fin Q → ℕ} {X n : ℕ} {P : Finset Pt} {es es' : List Ev} (h : GoodHist χ X n P (es ++ es')) : GoodHist χ X n P es :=
  fun p q r e => h p q (r ++ es') (by rw [e]; simp)

/-- The events from the date `s` to the date `t`. -/
def evsF (C : Ctx a c) (s t : ℕ) : List Ev := ((evs C).take t).drop s

theorem evsF_split (C : Ctx a c) {s t : ℕ} (h : s ≤ t) : (evs C).take t = (evs C).take s ++ evsF C s t := by
  unfold evsF
  conv_lhs => rw [← List.take_append_drop s ((evs C).take t), List.take_take, min_eq_left h]

theorem evsF_self (C : Ctx a c) (s : ℕ) : evsF C s s = [] := by
  unfold evsF; exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)

theorem evsF_succ (C : Ctx a c) {s t : ℕ} (h : s ≤ t) (ht : t < C.zs.length) : evsF C s (t + 1) = evsF C s t ++ [evOf C.zs[t]] := by
  unfold evsF
  rw [evs_take C ht, List.drop_append_of_le_length]
  rw [List.length_take, evs, List.length_map]; omega

theorem evsF_len (C : Ctx a c) {s t : ℕ} : (evsF C s t).length ≤ t - s := by unfold evsF; rw [List.length_drop, List.length_take]; omega

/-- **Everything about the time from `s` to `t`.** -/
theorem since (C : Ctx a c) {s t : ℕ} (h : s ≤ t) (ht : t ≤ C.zs.length) : runEv (ptsF C s) (evsF C s t) = ptsF C t ∧ OkRun (ptsF C s) (evsF C s t) ∧ GoodHist (chiOf C.ws) (wX C) (nY C) (ptsF C s) (evsF C s t) ∧
    GoodHist (chiOf C.ws) (wX C) (nY C) (turn (wX C) (nY C) (ptsF C s)) ((evsF C s t).map (Ev.turn (wX C) (nY C))) := by
  obtain ⟨a1, a2⟩ := ptsF_run C t ht
  have s1 := (ptsF_run C s (h.trans ht)).1
  obtain ⟨g1, g2⟩ := hist_good C
  have cut : evs C = (evs C).take s ++ (evsF C s t ++ (evs C).drop t) := by rw [← List.append_assoc, ← evsF_split C h, List.take_append_drop]
  rw [evsF_split C h, runEv_append, s1] at a1
  rw [evsF_split C h, okRun_append, s1] at a2
  refine ⟨a1, a2.2, ?_, ?_⟩
  · rw [cut] at g1
    have := g1.suffix.front
    rwa [s1] at this
  · rw [cut, List.map_append, List.map_append] at g2
    have := g2.suffix.front
    rwa [← turn_run, s1] at this

theorem ptsF_inside (C : Ctx a c) (t : ℕ) : ∀ p ∈ ptsF C t, (1 ≤ p.1 ∧ p.1 ≤ (wX C : ℕ)) ∧ 1 ≤ p.2 ∧ p.2 ≤ (nY C : ℕ) := fun p hp => by
  have := C.inside t p (List.mem_toFinset.1 hp)
  rw [wX_eq, nY_eq]; omega

theorem head_slot (C : Ctx a c) {t : ℕ} (h : t < C.zs.length) : 1 ≤ (evOf C.zs[t]).c.1 ∧ (evOf C.zs[t]).c.1 ≤ (wX C : ℕ) := by
  have := C.head_col false h
  rw [wX_eq]; change 1 ≤ C.zs[t].head.1 ∧ C.zs[t].head.1 ≤ _
  change 0 < C.zs[t].head.1 ∧ C.zs[t].head.1 ≤ _ at this
  omega

end RangeLIS.PaperText.Below
