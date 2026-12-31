import RangeLIS.Short.GroupBoxRun

/-!
# Short proof: lem:group-boxes, all boxes as `Work`s

`works_spec`: from the works of the marked terms one makes one list of works, one for each box, with the hypotheses of `lem_group_boxes`; its counts of flags are sums over the terms.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed}

/-- The place of a term. -/
abbrev bx (G : GView) (t : Mk G) : Term := (tvOf G t.1).box

open Classical in
/-- The work of the box `i`: that of the term that contains it; `cut`, if a term meets it; otherwise `ΔT_f = 0`. -/
noncomputable def workAt (G : GView) (pr : ℕ → Pre) (wk : Mk G → ℕ → Work (Mk G) (fun t => Fin (lays (tvOf G t.1)).length)) (i : ℕ) : Work (Mk G) (fun t => Fin (lays (tvOf G t.1)).length) :=
  if h : ∃ t, inT (bx G t) (pr i) = true then wk h.choose i else if ∃ t, meets (bx G t) (pr i) = true then workOf G (pr i) .cut none (fun _ => none) else workOf G (pr i) .low (some 0) fun _ => none

/-- A box that a term contains meets no other term. -/
theorem in_unique (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {p : Pre} (g : PreGood C W (X.group f) D f u p) {s t : Mk (X.group f)} (hs : inT (bx _ s) p = true) (ht : meets (bx _ t) p = true) : s = t := by
  have gs := (term_good A hf (mk_term A hf s.2).1).box; have gt := (term_good A hf (mk_term A hf t.2).1).box
  have h1 := pre_le' A hf g; have h2 := g.half.ends.2.2
  obtain ⟨x, z, h, r⟩ := (meets_iff h1 h2 gt.1.x gt.2).1.1 ht
  exact Subtype.ext (rect_unique A hf (mk_term A hf s.2).1 (mk_term A hf t.2).1 ((meets_iff h1 h2 gs.1.x gs.2).2.1 hs x z h) r)

theorem in_meets (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {p : Pre} (g : PreGood C W (X.group f) D f u p) {t : Mk (X.group f)} (ht : inT (bx _ t) p = true) : meets (bx _ t) p = true := by
  have gt := (term_good A hf (mk_term A hf t.2).1).box
  have h1 := pre_le' A hf g; have h2 := g.half.ends.2.2
  obtain ⟨m1, m2⟩ := meets_iff h1 h2 gt.1.x gt.2
  exact m1.2 ⟨_, _, ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩, m2.1 ht _ _ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩⟩

variable {pr : ℕ → Pre} {l : ℕ} {wk : Mk (X.group f) → ℕ → Work (Mk (X.group f)) (fun t => Fin (lays (tvOf (X.group f) t.1)).length)} {φ : Mk (X.group f) → ℕ}

theorem workAt_in (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {i : ℕ} (g : PreGood C W (X.group f) D f u (pr i)) {t : Mk (X.group f)} (ht : inT (bx _ t) (pr i) = true) : workAt (X.group f) pr wk i = wk t i := by
  have h : ∃ t, inT (bx (X.group f) t) (pr i) = true := ⟨t, ht⟩
  unfold workAt
  rw [dif_pos h, in_unique A hf g h.choose_spec (in_meets A hf g ht)]

theorem rows_at {t : Mk (X.group f)} {B : List Pre} {res : List (Option ℤ)} {φ : ℕ} {I : List ℕ} {w : ℕ → Work (Mk (X.group f)) (fun t => Fin (lays (tvOf (X.group f) t.1)).length)} (hB : B = I.map pr) (T : TermOut C W (X.group f) u D f P t B res φ (I.map w)) {i : ℕ} (hi : i ∈ I) :
    (w i).B = (pr i).q.B ∧ (w i).Good (stepOf C W (X.group f) u D f P) (High (X.group f)) ∧ ((w i).kind = .low ∨ (w i).kind = .high t) ∧
      ∀ t', (w i).kind = .high t' → by classical exact 3 * (stepOf C W (X.group f) u D f P).m t' < (Finset.univ.filter fun γ => ((w i).job t' γ).isSome).card := by
  have := T.rows
  rw [hB, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at this
  exact this i hi

/-- **One work for each box.** -/
theorem workAt_ok (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hP : ∀ t, (P t).toTerm = bx (X.group f) t) (good : ∀ i < l, PreGood C W (X.group f) D f u (pr i))
    (T : ∀ t, ∃ res, TermOut C W (X.group f) u D f P t ((inL (bx _ t) pr l).map pr) res (φ t) ((inL (bx _ t) pr l).map (wk t))) {i : ℕ} (hi : i < l) :
    let w := workAt (X.group f) pr wk i
    w.B = (pr i).q.B ∧ w.Good (stepOf C W (X.group f) u D f P) (High (X.group f)) ∧ (∀ t', w.kind = .high t' → by classical exact 3 * (stepOf C W (X.group f) u D f P).m t' < (Finset.univ.filter fun γ => (w.job t' γ).isSome).card) ∧
      (∀ t, w.kind = .high t → inT (bx (X.group f) t) (pr i) = true) ∧ (w.kind = .low → w.ansT = none → ∃ t, inT (bx (X.group f) t) (pr i) = true) := by
  classical
  intro w
  have g := good i hi
  by_cases h : ∃ t, inT (bx (X.group f) t) (pr i) = true
  · obtain ⟨t, ht⟩ := h
    have e : w = wk t i := workAt_in A hf g ht
    obtain ⟨res, To⟩ := T t
    obtain ⟨r1, r2, r3, r4⟩ := rows_at rfl To (mem_inL.2 ⟨hi, ht⟩)
    rw [e]
    refine ⟨r1, r2, r4, fun t' h' => ?_, fun _ _ => ⟨t, ht⟩⟩
    rcases r3 with r3 | r3 <;> rw [r3] at h'
    · cases h'
    · rw [← Kind.high.inj h']; exact ht
  · have h1 := pre_le' A hf g; have h2 := g.half.ends.2.2
    have mt := fun t => meets_iff (p := pr i) h1 h2 (term_good A hf (mk_term A hf (j := t.1) (t : Mk (X.group f)).2).1).box.1.x (term_good A hf (mk_term A hf t.2).1).box.2
    by_cases c : ∃ t, meets (bx (X.group f) t) (pr i) = true
    · have e : w = workOf (X.group f) (pr i) .cut none fun _ => none := by show workAt _ _ _ _ = _; unfold workAt; rw [dif_neg h, if_pos c]
      rw [e]
      refine ⟨rfl, work_good A hf g (fun _ => ?_) (fun h => by cases h) (fun t h => by cases h), (fun t h => by cases h), (fun t h => by cases h), fun h => by cases h⟩
      obtain ⟨t, ht⟩ := c
      refine ⟨t, ?_⟩
      rw [hP t]
      refine ⟨(mt t).1.1 ht, ?_⟩
      by_contra no
      push Not at no
      exact h ⟨t, (mt t).2.2 no⟩
    · have e : w = workOf (X.group f) (pr i) .low (some 0) fun _ => none := by show workAt _ _ _ _ = _; unfold workAt; rw [dif_neg h, if_neg c]
      rw [e]
      refine ⟨rfl, work_good A hf g (fun h => by cases h) (fun _ c' hc x z hx hz => ?_) (fun t h => by cases h), (fun t h => by cases h), (fun t h => by cases h), fun _ h => by cases h⟩
      cases Option.some.inj hc
      by_contra ne
      obtain ⟨⟨-, b1, b2⟩, ⟨s1, s2⟩, -⟩ := half_facts A hf g.half
      obtain ⟨j, hj, t, h3, h4, h5⟩ := step_marked A hf (x := x) (z := z) ⟨s1.1.1.trans hx.1, hx.2.trans s2.1.2⟩ ⟨b1.trans hz.1, hz.2.trans b2⟩ fun e => ne (by rw [e]; exact sub_self _)
      refine c ⟨⟨j, hj⟩, (mt ⟨j, hj⟩).1.2 ⟨x, z, ⟨hx, hz⟩, ?_⟩⟩
      have := (mk_term A hf hj).1
      rw [h3] at this
      show Rect (tvOf (X.group f) j).box x z
      rw [← Option.some.inj this]; exact ⟨h4, h5⟩

/-- **The flags of all boxes are sums over the terms.** -/
theorem flags_le (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hP : ∀ t, (P t).toTerm = bx (X.group f) t) (good : ∀ i < l, PreGood C W (X.group f) D f u (pr i))
    (T : ∀ t, ∃ res, TermOut C W (X.group f) u D f P t ((inL (bx _ t) pr l).map pr) res (φ t) ((inL (bx _ t) pr l).map (wk t))) :
    let Ls := (List.range l).map (workAt (X.group f) pr wk)
    flagsT Ls ≤ ∑ t, φ t ∧ ∀ t γ, flagsA Ls t γ ≤ φ t ∧ flagsC Ls t γ ≤ φ t := by
  classical
  intro Ls
  have key := fun i hi => workAt_ok A hf hP good T (i := i) hi
  have up : ∀ (t : Mk (X.group f)) (p : Work (Mk (X.group f)) (fun t => Fin (lays (tvOf (X.group f) t.1)).length) → Bool), (List.range l).countP (fun i => inT (bx _ t) (pr i) && p (workAt (X.group f) pr wk i)) ≤ ((inL (bx _ t) pr l).map (wk t)).countP p := fun t p => by
    rw [List.countP_map, inL, List.countP_filter]
    refine List.countP_mono_left fun i hi h => ?_
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [workAt_in A hf (good i (List.mem_range.1 hi)) h1] at h2
    exact Bool.and_eq_true_iff.2 ⟨h2, h1⟩
  refine ⟨?_, fun t γ => ⟨?_, ?_⟩⟩
  · unfold flagsT
    rw [List.countP_map]
    refine (countP_le_sum (List.range l) _ (fun t i => inT (bx (X.group f) t) (pr i) && decide ((workAt (X.group f) pr wk i).kind = .low ∧ (workAt (X.group f) pr wk i).ansT = none)) fun i hi h => ?_).trans (Finset.sum_le_sum fun t _ => (up t fun w => decide (w.kind = .low ∧ w.ansT = none)).trans ?_)
    · have h := of_decide_eq_true h
      obtain ⟨t, ht⟩ := (key i (List.mem_range.1 hi)).2.2.2.2 h.1 h.2
      exact ⟨t, Bool.and_eq_true_iff.2 ⟨ht, decide_eq_true h⟩⟩
    · obtain ⟨res, To⟩ := T t; exact To.flT
  · unfold flagsA
    rw [List.countP_map]
    obtain ⟨res, To⟩ := T t
    refine le_trans (List.countP_mono_left fun i hi h => ?_) ((up t fun w => decide (∃ j ∈ w.job t γ, j.ansA = none)).trans (To.flA γ))
    have h := of_decide_eq_true h
    exact Bool.and_eq_true_iff.2 ⟨(key i (List.mem_range.1 hi)).2.2.2.1 t h.1, decide_eq_true h.2⟩
  · unfold flagsC
    rw [List.countP_map]
    obtain ⟨res, To⟩ := T t
    refine le_trans (List.countP_mono_left fun i hi h => ?_) ((up t fun w => decide (∃ j ∈ w.job t γ, j.ansC = none)).trans (To.flC γ))
    have h := of_decide_eq_true h
    exact Bool.and_eq_true_iff.2 ⟨(key i (List.mem_range.1 hi)).2.2.2.1 t h.1, decide_eq_true h.2⟩

end

end RangeLIS.Short.Grp
