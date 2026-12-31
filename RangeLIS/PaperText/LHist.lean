import RangeLIS.PaperText.LSlots
import RangeLIS.PaperText.FWholeLow

/-!
# A run of the whole algorithm, with slots in steps of one

As `FWholeHist.lean`, but the slot `k` of the text is the slot `k` here, and the last slot is `X = |f| ≤ 12n`.  Heights are still counted in steps of two: they play no part in a division.
`ptsP C t`: the points at the date `t`; `evP C`: the events.  `hist_plain`: in both grids all high rectangles are good while they are in use.
-/

namespace RangeLIS.PaperText.Below.All
open Finset
open RangeLIS.BelowHalf (Phase)
open RangeLIS.BelowHalf.Frame (Ctx)
open RangeLIS.BelowHalf.Odds (gridAt gridN between)

variable {a c : ℕ}

/-- The slot of the text. -/
def half (p : Pt) : Pt := (p.1 / 2, p.2)

def slidE (σ : ℤ) (e : Ev) : Ev := ⟨slid σ e.c, e.ins⟩

/-! ### Runs in the two countings -/

section runs
variable {σ : ℤ} {P : Finset Pt} {es : List Ev} {X n : ℕ}

theorem one_slid : OneEach (P.image (slid σ)) ↔ OneEach P := by
  constructor
  · intro h c hc d hd e
    exact slid_inj σ (h _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hd) (e.imp (fun e => by change 2 * c.1 - σ = 2 * d.1 - σ; rw [e]) id))
  · intro h c hc d hd e
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
    obtain ⟨d, hd', rfl⟩ := mem_image.1 hd
    rw [h c hc' d hd' (e.imp (fun e => by change 2 * c.1 - σ = 2 * d.1 - σ at e; omega) id)]

theorem app_slid (e : Ev) : (slidE σ e).app (P.image (slid σ)) = (e.app P).image (slid σ) := by
  unfold Ev.app slidE
  split_ifs
  · exact (image_insert _ _ _).symm
  · exact (image_erase (slid_inj σ) _ _).symm

theorem run_slid : ∀ (es : List Ev) (P : Finset Pt), runEv (P.image (slid σ)) (es.map (slidE σ)) = (runEv P es).image (slid σ)
  | [], _ => rfl
  | e :: es, P => by
    change runEv ((slidE σ e).app (P.image (slid σ))) (es.map (slidE σ)) = _
    rw [app_slid]; exact run_slid es _

theorem ok_slid {e : Ev} (h : (slidE σ e).Ok (P.image (slid σ))) : e.Ok P := by
  unfold Ev.Ok slidE at *
  simp only at h
  split_ifs at h ⊢
  · exact ⟨fun hc => h.1 (mem_image_of_mem _ hc), one_slid.1 (by rw [image_insert]; exact h.2)⟩
  · obtain ⟨d, hd, e'⟩ := mem_image.1 h
    rwa [← slid_inj σ e']

theorem okRun_slid : ∀ {es : List Ev} {P : Finset Pt}, OkRun (P.image (slid σ)) (es.map (slidE σ)) → OkRun P es
  | [], _, _ => trivial
  | e :: es, P, h => ⟨ok_slid h.1, okRun_slid (by have := h.2; rwa [app_slid] at this)⟩

theorem turn_slid (P : Finset Pt) : turn (2 * X : ℕ) n (P.image (slid 0)) = (turn X n P).image (slid 1) := by
  unfold turn
  rw [image_image, image_image]
  refine image_congr fun c _ => ?_
  change ((2 * X : ℕ) + 1 - (2 * c.1 - 0), _) = (2 * (X + 1 - c.1) - 1, _)
  exact Prod.ext (by push_cast; ring) rfl

theorem turnE_slid (e : Ev) : (slidE 0 e).turn (2 * X : ℕ) n = slidE 1 (e.turn X n) := by
  unfold Ev.turn slidE
  congr 1
  exact Prod.ext (by change ((2 * X : ℕ) : ℤ) + 1 - (2 * e.c.1 - 0) = 2 * (X + 1 - e.c.1) - 1; push_cast; ring) rfl

/-- `σ` for one of the two grids. -/
def sg (g : Bool) : ℤ := if g then 1 else 0

theorem sg_or (g : Bool) : sg g = 0 ∨ sg g = 1 := by cases g <;> simp [sg]

theorem ptsAt_slid (g : Bool) (d : ℕ) : ptsAt (2 * X) n (P.image (slid 0)) (es.map (slidE 0)) g d = (ptsAt X n P es g d).image (slid (sg g)) := by
  unfold ptsAt
  rw [← List.map_take, run_slid]
  cases g
  · rfl
  · exact turn_slid _

theorem evsAt_slid (g : Bool) (d₀ d : ℕ) : evsAt (2 * X) n (es.map (slidE 0)) g d₀ d = (evsAt X n es g d₀ d).map (slidE (sg g)) := by
  unfold evsAt
  rw [← List.map_take, ← List.map_drop]
  cases g
  · rfl
  · simp only [ite_true, List.map_map]
    exact List.map_congr_left fun e _ => turnE_slid e

theorem inBox_slid (hσ : σ = 0 ∨ σ = 1) (a b x z : ℤ) (l : List Ev) : ((l.map (slidE σ)).filter fun e => decide (e.InBox (2 * a) (2 * b) x z)).length = (l.filter fun e => decide (e.InBox a b x z)).length := by
  rw [List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun e _ => ?_)
  refine decide_eq_decide.2 ?_
  change 2 * a < 2 * e.c.1 - σ ∧ 2 * e.c.1 - σ ≤ 2 * b ∧ x < e.c.2 ∧ e.c.2 ≤ z ↔ a < e.c.1 ∧ e.c.1 ≤ b ∧ x < e.c.2 ∧ e.c.2 ≤ z
  omega

/-- **If no case fails when slots are counted in steps of two, then none fails when they are counted in steps of one.** -/
theorem no_case_slid {Q : ℕ} {χ : Fin Q → ℕ} {M : ℕ} (h : ¬ ∃ q ∈ cases (2 * X) n M, q.Ok (2 * X) n (P.image (slid 0)) (es.map (slidE 0)) ∧ q.Fails (2 * X) n (P.image (slid 0)) (es.map (slidE 0)) χ) :
    ¬ ∃ q ∈ cases X n M, q.Ok X n P es ∧ q.Fails X n P es χ := by
  rintro ⟨⟨⟨g, d₀, d⟩, ⟨a, b⟩, ⟨x₁, z₂, x, z⟩⟩, hc, ok, fail⟩
  refine h ⟨((g, d₀, d), (2 * a, 2 * b), (x₁, z₂, x, z)), ?_, ?_, ?_⟩
  · simp only [cases, mem_product, mem_univ, mem_range, mem_Icc, true_and] at hc ⊢
    push_cast
    omega
  · unfold Case.Ok at ok ⊢
    simp only [ptsAt_slid, evsAt_slid, tr_slid (sg_or g), inBox_slid (sg_or g)]
    obtain ⟨k1, k2, k3⟩ := ok
    exact ⟨k1, by omega, k3⟩
  · unfold Case.Fails at fail ⊢
    simp only [ptsAt_slid, misses_slid (sg_or g)]
    exact fail

end runs

/-! ### The run -/

/-- The last slot `X`. -/
def xP (C : Ctx a c) : ℕ := C.f.length
/-- The points at the date `t`. -/
def ptsP (C : Ctx a c) (t : ℕ) : Finset Pt := (ptsF C t).image half
def evH (z : Phase) : Ev := ⟨half z.head, z.fill⟩
/-- The events. -/
def evP (C : Ctx a c) : List Ev := C.zs.map evH

theorem wX_two (C : Ctx a c) : wX C = 2 * xP C := rfl

theorem slid_half {p : Pt} (h : 2 ∣ p.1) : slid 0 (half p) = p := Prod.ext (by change 2 * (p.1 / 2) - 0 = p.1; omega) rfl

theorem even_pts (C : Ctx a c) (t : ℕ) {p : Pt} (h : p ∈ ptsF C t) : 2 ∣ p.1 := by
  obtain ⟨k, q, -, rfl⟩ := BelowHalf.mem_gridOf.1 (List.mem_toFinset.1 h)
  exact ⟨k + 1, by ring⟩

theorem even_head (z : Phase) : 2 ∣ z.head.1 := ⟨z.slot + 1, by change 2 * (z.slot : ℤ) + 2 = _; ring⟩

theorem ptsF_slid (C : Ctx a c) (t : ℕ) : ptsF C t = (ptsP C t).image (slid 0) := by
  unfold ptsP
  rw [image_image]
  conv_lhs => rw [← image_id (s := ptsF C t)]
  exact image_congr fun p hp => (slid_half (even_pts C t (mem_coe.1 hp))).symm

theorem evOf_slid (z : Phase) : evOf z = slidE 0 (evH z) := by
  unfold evOf slidE evH; rw [slid_half (even_head z)]

theorem evs_slid (C : Ctx a c) : evs C = (evP C).map (slidE 0) := by
  unfold evs evP; rw [List.map_map]; exact List.map_congr_left fun z _ => evOf_slid z

theorem ptsP_one (C : Ctx a c) (t : ℕ) : OneEach (ptsP C t) := one_slid.1 (by rw [← ptsF_slid]; exact ptsF_one C t)

theorem ptsP_run (C : Ctx a c) {t : ℕ} (h : t ≤ C.zs.length) : runEv (ptsP C 0) ((evP C).take t) = ptsP C t ∧ OkRun (ptsP C 0) ((evP C).take t) := by
  obtain ⟨h1, h2⟩ := ptsF_run C t h
  rw [evs_slid, ptsF_slid, ← List.map_take] at h1 h2
  rw [run_slid, ptsF_slid C t] at h1
  exact ⟨image_injective (slid_inj 0) h1, okRun_slid h2⟩

theorem evP_ok (C : Ctx a c) : OkRun (ptsP C 0) (evP C) := by
  have := (ptsP_run C le_rfl).2
  rwa [List.take_of_length_le (by unfold evP; rw [List.length_map])] at this

theorem ptsP_next (C : Ctx a c) {t : ℕ} (h : t < C.zs.length) : (evH C.zs[t]).Ok (ptsP C t) ∧ (evH C.zs[t]).app (ptsP C t) = ptsP C (t + 1) := by
  obtain ⟨h1, h2⟩ := ptsF_next C h
  rw [evOf_slid, ptsF_slid] at h1 h2
  rw [app_slid, ptsF_slid C (t + 1)] at h2
  exact ⟨ok_slid h1, image_injective (slid_inj 0) h2⟩

/-- No case fails: this is what the library says of the random numbers of a run (`Ctx.good`). -/
theorem no_case (C : Ctx a c) : ¬ ∃ q ∈ cases (wX C) (nY C) (evs C).length, q.Ok (wX C) (nY C) (ptsF C 0) (evs C) ∧ q.Fails (wX C) (nY C) (ptsF C 0) (evs C) (chiOf C.ws) := by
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

/-- **"All pairs" for this run**: in both grids, all high rectangles are good while they are in use. -/
theorem hist_plain (C : Ctx a c) : GoodHist (chiOf C.ws) (xP C) (nY C) (ptsP C 0) (evP C) ∧
    GoodHist (chiOf C.ws) (xP C) (nY C) (turn (xP C) (nY C) (ptsP C 0)) ((evP C).map (Ev.turn (xP C) (nY C))) := by
  refine goodHist_of_use fun u hu => good_of_cases (evP_ok C) (ptsP_one C 0) _ (no_case_slid ?_) u hu
  have h := no_case C
  rw [ptsF_slid C 0, evs_slid, List.length_map] at h
  exact h

end RangeLIS.PaperText.Below.All
