import RangeLIS.Short.ClockDefs
import RangeLIS.Curve.HonestDates
import RangeLIS.Curve.KPickRow
import RangeLIS.Curve.UFFrHist
import RangeLIS.Curve.THClose

/-!
# Short proof, the clock: the lists of points are the true ones

**Paper:** `sec:periods`: "When a unit is replaced, the new unit has the same slab, heights and sources … The terms, the calculations and the size are new."

`after_dated`: the list of a unit's points at one date with its events until a second date gives the list at the second date.  So the clock can build the structure for the date `τ₀` and the unit in its place.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev OneEach)
open RangeLIS.Curve.Ind (Place Truth)
open RangeLIS.Curve.Ind.Tall (pop_step pop_single)

variable {b : ℕ} {W : Truth} {J : Place} {D D' : ℕ}

theorem mem_pts {c : PaperText.Below.Pt} : c ∈ ptsOf W J D ↔ c ∈ J.pop W D := by unfold ptsOf; rw [List.mem_mergeSort, Finset.mem_toList]

theorem pts_len : (ptsOf W J D).length = (J.pop W D).card := by unfold ptsOf; rw [List.length_mergeSort, Finset.length_toList]

/-- By increasing slots, all different. -/
theorem pts_rise (hW : W.Ok b) : (ptsOf W J D).Pairwise fun c c' => c.1 < c'.1 := by
  have h1 : (ptsOf W J D).Pairwise fun c c' => c.1 ≤ c'.1 := by
    have := List.pairwise_mergeSort (le := fun c c' : PaperText.Below.Pt => decide (c.1 ≤ c'.1)) (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (J.pop W D).toList
    exact this.imp fun h => by simpa using h
  have h2 : (ptsOf W J D).Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  refine (h1.and h2).imp_of_mem fun {c c'} hc hc' h => ?_
  rcases lt_or_eq_of_le h.1 with h3 | h3
  · exact h3
  · exact (h.2 (pop_single hW J D c (mem_pts.1 hc) c' (mem_pts.1 hc') (Or.inl h3))).elim

/-- A list by increasing slots is known by its members. -/
theorem rise_eq {A B : List PaperText.Below.Pt} (hA : A.Pairwise fun c c' => c.1 < c'.1) (hB : B.Pairwise fun c c' => c.1 < c'.1) (h : ∀ c, c ∈ A ↔ c ∈ B) : A = B := by
  have nd : ∀ {A : List PaperText.Below.Pt}, A.Pairwise (fun c c' => c.1 < c'.1) → A.Nodup := fun h => h.imp fun h e => by rw [e] at h; omega
  exact ((List.perm_ext_iff_of_nodup (nd hA) (nd hB)).2 h).eq_of_pairwise (fun a b _ _ h h' => by omega) hA hB

theorem put_mem {c c' : PaperText.Below.Pt} : ∀ {l : List PaperText.Below.Pt}, c' ∈ putPt c l ↔ c' = c ∨ c' ∈ l
  | [] => by simp [putPt]
  | a :: l => by
    unfold putPt; split_ifs
    · simp
    · rw [List.mem_cons, put_mem, List.mem_cons]; tauto

theorem put_rise {c : PaperText.Below.Pt} : ∀ {l : List PaperText.Below.Pt}, l.Pairwise (fun c c' => c.1 < c'.1) → (∀ c' ∈ l, c'.1 ≠ c.1) → (putPt c l).Pairwise fun c c' => c.1 < c'.1
  | [], _, _ => by simp [putPt]
  | a :: l, h, h' => by
    have ha := h' a List.mem_cons_self
    rw [List.pairwise_cons] at h
    unfold putPt; split_ifs with hc
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h.1 x hx; omega
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, put_rise h.2 fun x hx => h' x (List.mem_cons_of_mem _ hx)⟩
      rcases put_mem.1 hx with rfl | hx
      · omega
      · exact h.1 x hx

theorem after_append (Z : List PaperText.Below.Pt) (l l' : List (ℕ × Ev)) : after Z (l ++ l') = after (after Z l) l' := List.foldl_append

/-- **The points at a later date.** -/
theorem after_dated (hW : W.Ok b) (h : D ≤ D') : after (ptsOf W J D) (J.dated W D D') = ptsOf W J D' := by
  induction D', h using Nat.le_induction with
  | base => rw [Place.dated_birth]; rfl
  | succ t ht ih =>
    rw [Place.dated_succ J ht, after_append, ih]
    rcases pop_step hW J t with ⟨h1, h2⟩ | ⟨e, h1, h2⟩
    · rw [h1]; unfold ptsOf; rw [h2]; rfl
    · rw [h1]
      show onePt (ptsOf W J t) e = _
      unfold onePt
      split_ifs at h2 ⊢ with hi
      · refine rise_eq (put_rise (pts_rise hW) fun c hc q => ?_) (pts_rise hW) fun c => ?_
        · have hc' := mem_pts.1 hc
          have : c = e.c := pop_single hW J (t + 1) c (by rw [h2.2]; exact Finset.mem_insert_of_mem hc') e.c (by rw [h2.2]; exact Finset.mem_insert_self _ _) (Or.inl q)
          exact h2.1 (this ▸ hc')
        · rw [put_mem, mem_pts, mem_pts, h2.2, Finset.mem_insert]
      · have nd : (ptsOf W J t).Nodup := (pts_rise hW).imp fun h e => by rw [e] at h; omega
        refine rise_eq ((pts_rise hW).sublist List.erase_sublist) (pts_rise hW) fun c => ?_
        rw [nd.mem_erase_iff, mem_pts, mem_pts, h2.2, Finset.mem_erase]

/-- A part of the heights. -/
theorem pts_sub (hW : W.Ok b) {d e : ℤ} (hd : J.d ≤ d) (he : e ≤ J.e) (D₀ : ℕ) : (ptsOf W J D).filter (fun c => decide (d < c.2 ∧ c.2 ≤ e)) = ptsOf W ⟨J.g, J.a, J.b, d, e, D₀⟩ D := by
  refine rise_eq ((pts_rise hW).filter _) (pts_rise hW) fun c => ?_
  rw [List.mem_filter, mem_pts, mem_pts, Curve.Ind.Logs.mem_pop, Curve.Ind.Logs.mem_pop, decide_eq_true_eq]
  show (c ∈ J.file W D ∧ _) ∧ _ ↔ c ∈ J.file W D ∧ _
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    have h5 : d < c.2 ∧ c.2 ≤ e := h4
    exact ⟨⟨h1, h2, by omega, by omega⟩, h4⟩

/-- Different heights: at most `e - d` points. -/
theorem pts_few (hW : W.Ok b) (h : J.d ≤ J.e) : ((ptsOf W J D).length : ℤ) ≤ J.e - J.d := by
  rw [pts_len, ← Finset.card_image_of_injOn (f := Prod.snd) fun c hc c' hc' q => pop_single hW J D c hc c' hc' (Or.inr q)]
  have : (J.pop W D).image Prod.snd ⊆ Finset.Ioc J.d J.e := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    have := (Curve.Ind.Logs.mem_pop.1 hc).2.2
    exact Finset.mem_Ioc.2 ⟨this.1, this.2⟩
  have := Finset.card_le_card this
  rw [Int.card_Ioc] at this; omega

theorem after_len (Z : List PaperText.Below.Pt) (l : List (ℕ × Ev)) : (after Z l).length ≤ Z.length + l.length := by
  induction l generalizing Z with
  | nil => exact le_rfl
  | cons v l ih =>
    have put : ∀ (c : PaperText.Below.Pt) l, (putPt c l).length = l.length + 1 := fun c l => by
      induction l with
      | nil => rfl
      | cons a l ih => unfold putPt; split_ifs <;> simp [ih]
    have h1 : (onePt Z v.2).length ≤ Z.length + 1 := by
      unfold onePt; split_ifs
      · exact (put _ _).le
      · exact (List.length_erase_le).trans (Nat.le_succ _)
    refine (ih (onePt Z v.2)).trans ?_
    rw [List.length_cons]; omega

end RangeLIS.Short.Clock
