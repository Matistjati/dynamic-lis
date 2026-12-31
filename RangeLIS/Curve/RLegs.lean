import RangeLIS.Curve.RBirthStatements
import RangeLIS.Curve.RShift
import RangeLIS.BelowHalf.SelGridRows

/-!
# The two legs of a layer with the steep extension: `LegPath` proved

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

Source: H, "These extensions preserve increasing differences"; paper 2, one event is a mask (`gridMat_raised`, `gridMat_box`).

* `down_near`, `up_near`: a step of one in the height changes a score by at most one, because each height has at most one point.
* `first_rising`, `second_rising`: increasing differences of the extended legs for every slope `L ≥ 1`.
* `first_edit`, `second_edit`: one point more is one added on a mask, which has no artificial entry.
* **`legPath`**: `c` events give `Path` with `c` steps for both legs.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)
open RangeLIS.BelowHalf.Ord (gridMat gridMask gridMat_raised gridMat_box gridMask_ok Northwest Convex column_nw)
open RangeLIS.BelowHalf.Sel (Marks score_diff)

variable {Z Z' : List Point} {a b x₀ x₁ p₀ p₁ z₀ z₁ L : ℤ} {mk : ℤ → Point}

/-! ### Scores and heights -/

theorem score_pos (Z : List Point) (u v : Point) : 0 ≤ score Z u v := by unfold score; positivity

theorem score_flat {u v : Point} (h : v.2 ≤ u.2) : score Z u v = 0 := by
  have : Z.filter (WaveLIS.interior u v) = [] := List.filter_eq_nil_iff.2 fun r _ => by simp only [WaveLIS.interior, decide_eq_true_eq]; omega
  unfold score; rw [this]; rfl

/-- At most one point for each height. -/
theorem few_heights (hn : (Z.map Prod.snd).Nodup) {x x' : ℤ} (h : x ≤ x') : ((Z.filter fun r => decide (x < r.2 ∧ r.2 ≤ x')).length : ℤ) ≤ x' - x := by
  have n : ((Z.filter fun r => decide (x < r.2 ∧ r.2 ≤ x')).map Prod.snd).Nodup := hn.sublist (List.filter_sublist.map _)
  have s : ((Z.filter fun r => decide (x < r.2 ∧ r.2 ≤ x')).map Prod.snd).toFinset ⊆ Finset.Ioc x x' := fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_Ioc.2 (by simpa using (List.mem_filter.1 hr).2)
  have c := Finset.card_le_card s
  rw [List.toFinset_card_of_nodup n, List.length_map, Int.card_Ioc] at c
  omega

theorem down_near (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) (a : ℤ) {x x' : ℤ} (h : x ≤ x') (q : Point) : score Z (a, x) q ≤ score Z (a, x') q + (x' - x) := by
  have := score_diff hZ (a, x) q (a, x') q (fun r => decide (x < r.2 ∧ r.2 ≤ x')) fun r _ h1 h2 => by
    simp only [WaveLIS.interior, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 ⊢; omega
  have := few_heights hn h
  omega

theorem up_near (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) (b : ℤ) {x x' : ℤ} (h : x ≤ x') (q : Point) : score Z q (b, x') ≤ score Z q (b, x) + (x' - x) := by
  have := score_diff hZ q (b, x') q (b, x) (fun r => decide (x < r.2 ∧ r.2 ≤ x')) fun r _ h1 h2 => by
    simp only [WaveLIS.interior, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 ⊢; omega
  have := few_heights hn h
  omega

/-! ### Increasing differences -/

theorem slope {L d : ℤ} (hL : 1 ≤ L) (h : 0 ≤ d) : d ≤ L * d := by nlinarith

/-- **"These extensions preserve increasing differences"**, first leg. -/
theorem first_rising (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) (hm : Marks a b p₀ p₁ mk) (hL : 1 ≤ L) (x₀ x₁ : ℤ) : Rising (full x₀ x₁ p₀ p₁) (legFirst Z a mk L) := by
  intro x x' p p' _ hx f hp hp'
  have hf := feas_full.1 f
  have hq : p' ≤ p₁ := by simp only [full] at hp'; omega
  obtain ⟨n1, n2⟩ := hm.nw p p' hf.2 ⟨hf.2.1.trans hp, hq⟩ hp
  have c1 := (hm.col p hf.2.1 hf.2.2).1
  have c2 := (hm.col p' (hf.2.1.trans hp) hq).1
  have mono : ∀ {u v : ℤ}, u ≤ v → v ≤ (mk p).2 → score Z (a, u) (mk p') + score Z (a, v) (mk p) ≤ score Z (a, u) (mk p) + score Z (a, v) (mk p') := fun {u v} h1 h2 =>
    (grid_monge hZ (⟨le_rfl, h1⟩ : NW (a, u) (a, v)) ⟨n1, n2⟩ (⟨c2, h1.trans (h2.trans n2)⟩ : ((a, u) : Point) ≤ mk p') (⟨c1, h2⟩ : ((a, v) : Point) ≤ mk p)).2.2
  have z0 : ∀ y, (mk p').2 ≤ y → score Z (a, y) (mk p') = 0 := fun y h => score_flat h
  have near := fun {u v : ℤ} (h : u ≤ v) => down_near hZ hn a h (mk p')
  have pos := score_pos Z (a, (mk p).2) (mk p)
  unfold legFirst
  by_cases h1 : x' ≤ (mk p).2
  · rw [if_pos (hx.trans (h1.trans n2)), if_pos h1, if_pos (hx.trans h1), if_pos (h1.trans n2)]
    exact mono hx h1
  · rw [if_neg h1]
    rw [not_le] at h1
    by_cases h2 : x ≤ (mk p).2
    · rw [if_pos (h2.trans n2), if_pos h2]
      have m := mono h2 le_rfl
      by_cases h3 : x' ≤ (mk p').2
      · rw [if_pos h3]
        have := near h1.le
        have := slope hL (sub_nonneg.2 h1.le)
        linarith
      · rw [if_neg h3]
        have := near n2
        have := z0 _ le_rfl
        have := slope hL (sub_nonneg.2 n2)
        linarith
    · rw [if_neg h2]
      rw [not_le] at h2
      by_cases h3 : x' ≤ (mk p').2
      · rw [if_pos h3, if_pos (hx.trans h3)]
        have := near hx
        have := slope hL (sub_nonneg.2 hx)
        linarith
      · rw [if_neg h3]
        by_cases h4 : x ≤ (mk p').2
        · rw [if_pos h4]
          have := near h4
          have := z0 _ le_rfl
          have := slope hL (sub_nonneg.2 h4)
          linarith
        · rw [if_neg h4]; linarith

/-- The same for the second leg. -/
theorem second_rising (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) (hm : Marks a b p₀ p₁ mk) (hL : 1 ≤ L) (z₀ z₁ : ℤ) : Rising (full p₀ p₁ z₀ z₁) (legSecond Z b mk L) := by
  intro p p' j j' hp0 hp f hj _
  have hf := feas_full.1 f
  have hp0' : p₀ ≤ p := by simp only [Shape.Row, full] at hp0; omega
  obtain ⟨n1, n2⟩ := hm.nw p p' ⟨hp0', hp.trans hf.1.2⟩ hf.1 hp
  have c1 := (hm.col p hp0' (hp.trans hf.1.2)).2
  have c2 := (hm.col p' hf.1.1 hf.1.2).2
  have mono : ∀ {u v : ℤ}, u ≤ v → (mk p').2 ≤ u → score Z (mk p) (b, v) + score Z (mk p') (b, u) ≤ score Z (mk p) (b, u) + score Z (mk p') (b, v) := fun {u v} h1 h2 =>
    (grid_monge hZ ⟨n1, n2⟩ (⟨le_rfl, h1⟩ : NW (b, u) (b, v)) (⟨c1, n2.trans (h2.trans h1)⟩ : mk p ≤ ((b, v) : Point)) (⟨c2, h2⟩ : mk p' ≤ ((b, u) : Point))).2.2
  have near := fun {u v : ℤ} (h : u ≤ v) => up_near hZ hn b h (mk p)
  have pos := score_pos Z (mk p') (b, (mk p').2)
  have z0 : score Z (mk p) (b, (mk p).2) = 0 := score_flat le_rfl
  unfold legSecond
  by_cases h1 : (mk p').2 ≤ j
  · rw [if_pos (n2.trans (h1.trans hj)), if_pos h1, if_pos (n2.trans h1), if_pos (h1.trans hj)]
    exact mono hj h1
  · rw [if_neg h1]
    rw [not_le] at h1
    by_cases h2 : (mk p').2 ≤ j'
    · rw [if_pos (n2.trans h2), if_pos h2]
      have m := mono h2 le_rfl
      by_cases h3 : (mk p).2 ≤ j
      · rw [if_pos h3]
        have := near h1.le
        have := slope hL (sub_nonneg.2 h1.le)
        linarith
      · rw [if_neg h3]
        have := near n2
        have := slope hL (sub_nonneg.2 n2)
        linarith
    · rw [if_neg h2]
      rw [not_le] at h2
      by_cases h3 : (mk p).2 ≤ j
      · rw [if_pos h3, if_pos (h3.trans hj)]
        have := near hj
        have := slope hL (sub_nonneg.2 hj)
        linarith
      · rw [if_neg h3]
        by_cases h4 : (mk p).2 ≤ j'
        · rw [if_pos h4]
          have := near h4
          have := slope hL (sub_nonneg.2 h4)
          linarith
        · rw [if_neg h4]; linarith

/-! ### One event -/

theorem between (l h : ℤ) : Convex fun x => l ≤ x ∧ x ≤ h := fun _ _ _ h1 h2 h3 h4 => ⟨h1.1.trans h3, h4.trans h2.2⟩

/-- The point `z` adds one on a mask of the first leg. -/
theorem first_edit (hZ : Sorted Z) (hm : Marks a b p₀ p₁ mk) (z : Point) (x₀ x₁ L : ℤ) :
    Edit (full x₀ x₁ p₀ p₁) (legFirst (Z.erase z) a mk L) (legFirst Z a mk L) (gridMask Z z (fun x => x₀ ≤ x ∧ x ≤ x₁) (fun p => p₀ ≤ p ∧ p ≤ p₁) (fun x => (a, x)) mk) := by
  have r := gridMat_raised (I := fun x => x₀ ≤ x ∧ x ≤ x₁) (J := fun p => p₀ ≤ p ∧ p ≤ p₁) (s := fun x => (a, x)) (t := mk) hZ z
  refine ⟨fun x p h => feas_full.2 h.1, fun s t j k x p h1 h2 h3 h4 h5 h6 => gridMat_box hZ z (between _ _) (between _ _) (column_nw a _) hm.nw h1 h2 h3 h4 h5 h6, fun x p h => ?_, fun x p f h => ?_⟩
  · have o := gridMask_ok hZ h
    have q : x ≤ (mk p).2 := o.2.2
    unfold legFirst; rw [if_pos q, if_pos q]
    exact ((r x p).2 o).1 h
  · unfold legFirst
    by_cases q : x ≤ (mk p).2
    · rw [if_pos q, if_pos q]
      have g := feas_full.1 f
      exact ((r x p).2 ⟨g, (hm.col p g.2.1 g.2.2).1, q⟩).2 h
    · rw [if_neg q, if_neg q]

theorem second_edit (hZ : Sorted Z) (hm : Marks a b p₀ p₁ mk) (z : Point) (z₀ z₁ L : ℤ) :
    Edit (full p₀ p₁ z₀ z₁) (legSecond (Z.erase z) b mk L) (legSecond Z b mk L) (gridMask Z z (fun p => p₀ ≤ p ∧ p ≤ p₁) (fun j => z₀ ≤ j ∧ j ≤ z₁) mk fun j => (b, j)) := by
  have r := gridMat_raised (I := fun p => p₀ ≤ p ∧ p ≤ p₁) (J := fun j => z₀ ≤ j ∧ j ≤ z₁) (s := mk) (t := fun j => (b, j)) hZ z
  refine ⟨fun x p h => feas_full.2 h.1, fun s t j k x p h1 h2 h3 h4 h5 h6 => gridMat_box hZ z (between _ _) (between _ _) hm.nw (column_nw b _) h1 h2 h3 h4 h5 h6, fun p j h => ?_, fun p j f h => ?_⟩
  · have o := gridMask_ok hZ h
    have q : (mk p).2 ≤ j := o.2.2
    unfold legSecond; rw [if_pos q, if_pos q]
    exact ((r p j).2 o).1 h
  · unfold legSecond
    by_cases q : (mk p).2 ≤ j
    · rw [if_pos q, if_pos q]
      have g := feas_full.1 f
      exact ((r p j).2 ⟨g, (hm.col p g.1.1 g.1.2).2, q⟩).2 h
    · rw [if_neg q, if_neg q]

/-! ### A list of events -/

theorem Dates.good {c : ℕ} (h : Dates c Z Z') : Sorted Z' ∧ (Z'.map Prod.snd).Nodup := by
  induction h with
  | refl h1 h2 => exact ⟨h1, h2⟩
  | gone z _ ih => exact ⟨ih.1.sublist List.erase_sublist, ih.2.sublist (List.erase_sublist.map _)⟩
  | came z _ h1 h2 _ _ => exact ⟨h1, h2⟩

/-- **`c` events are `c` signed unit masks of each leg, and every matrix on the way has increasing differences.** -/
theorem legPath : LegPath := by
  intro c Z Z' a b x₀ x₁ p₀ p₁ z₀ z₁ L mk h hm hL
  induction h with
  | refl h1 h2 => exact ⟨.refl (first_rising h1 h2 hm hL _ _), .refl (second_rising h1 h2 hm hL _ _)⟩
  | gone z h ih =>
    have g := (Dates.gone z h).good
    exact ⟨.step ih.1 ⟨_, .inr (first_edit h.good.1 hm z _ _ L)⟩ (first_rising g.1 g.2 hm hL _ _), .step ih.2 ⟨_, .inr (second_edit h.good.1 hm z _ _ L)⟩ (second_rising g.1 g.2 hm hL _ _)⟩
  | came z h h1 h2 e ih =>
    subst e
    exact ⟨.step ih.1 ⟨_, .inl (first_edit h1 hm z _ _ L)⟩ (first_rising h1 h2 hm hL _ _), .step ih.2 ⟨_, .inl (second_edit h1 hm z _ _ L)⟩ (second_rising h1 h2 hm hL _ _)⟩

end RangeLIS.Curve
