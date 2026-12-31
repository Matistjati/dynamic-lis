import RangeLIS.Short.CellsDefs
import RangeLIS.Short.LeafLife
import RangeLIS.Curve.BDense

/-!
# Short proof: one rectangle of a crossing through its life

**Paper:** lem:dense, eq:quota.

* `trans_tr`: the scores of a place are the transfers of the file.
* `tr_drift`: "a score changes by at most the number of events".
* `cell_hits`: a hit in the words of paper 2 is a hit of a layer with the pivots in any numbering.
* `cell_dense`: `AllDense` for a rectangle with `M · events ≤ Λ`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Finset
open RangeLIS.PaperText.Below (Ev Hits offer tr ch span ptsAt evsAt pl mem_pl)
open RangeLIS.Curve (Sample.bins Sample.drawn Sample.missing legFirst legSecond)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term)

variable {W : Truth} {I : Place} {b u D : ℕ}

theorem trans_tr (hW : W.Ok b) (D : ℕ) {x z : ℤ} (h1 : I.d ≤ x) (h2 : x ≤ z) (h3 : z ≤ I.e) : transAt W I D x z = (tr (I.file W D) I.a I.b x z : ℤ) := by
  unfold transAt transfer
  rw [if_pos h2, pts_list hW]
  exact Curve.Little.strip_list hW D h1 h3

/-- The events of a part of the heights are events of the place. -/
theorem box_own {x z : ℤ} (h1 : I.d ≤ x) (h3 : z ≤ I.e) : ((evsAt W.X W.n W.es I.g u D).filter fun v => decide (v.InBox I.a I.b x z)).length ≤ (I.own W u D).length := by
  unfold Place.own
  refine List.Sublist.length_le (List.monotone_filter_right _ fun v hv => ?_)
  rw [decide_eq_true_eq] at hv ⊢
  exact ⟨hv.1, hv.2.1, h1.trans_lt hv.2.2.1, hv.2.2.2.trans h3⟩

theorem tr_drift (hW : W.Ok b) (h : u ≤ D) {x z : ℤ} (h1 : I.d ≤ x) (h3 : z ≤ I.e) : tr (I.file W D) I.a I.b x z ≤ tr (I.file W u) I.a I.b x z + (I.own W u D).length := by
  obtain ⟨-, r, e⟩ := PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g h
  have := Curve.Low.tr_run_in I.a I.b x z _ _ r
  rw [← e, List.countP_eq_length_filter] at this
  exact this.trans (Nat.add_le_add_left (box_own h1 h3) _)

/-- A hit at a pivot, in the extended legs. -/
theorem cell_hits (hW : W.Ok b) {ps : List PaperText.Below.Pt} {A : Finset PaperText.Below.Pt} (hA : ∀ p, p ∈ ps ↔ p ∈ A) (inside : ∀ p ∈ A, (I.a ≤ p.1 ∧ p.1 ≤ I.b) ∧ I.d ≤ p.2 ∧ p.2 ≤ I.e) {x z : ℤ}
    (h1 : I.d ≤ x) (h2 : x ≤ z) (h3 : z ≤ I.e) (h : Hits (I.file W D) I.a I.b A x z) : ((bare ps).at_ W I D).Hits (transAt W I D) x z := by
  obtain ⟨p, hp, p1, p2, e⟩ := h
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := inside p hp
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 ((hA p).2 hp)
  have mk : (bare ps).mk' (i + 1 : ℤ) = p := by
    show ps.toArray.getD ((i : ℤ) + 1 - 1).toNat (0, 0) = p
    rw [show ((i : ℤ) + 1 - 1).toNat = i by omega]
    simp [Array.getD, hi, ei]
  refine ⟨i + 1, ⟨by omega, ?_⟩, ?_⟩
  · show (i + 1 : ℤ) ≤ (ps.toArray.size : ℤ)
    rw [List.size_toArray]; omega
  · have inj := (Curve.Little.pop_each hW I D).slotInj
    have e1 : WaveLIS.score (ptsOf W I D) (I.a, x) p = (ch (I.file W D) (I.a, x) p : ℤ) := by
      rw [pts_list hW]; unfold Curve.Little.listOf
      rw [← PaperText.Below.ch_eq_score inj, Curve.Little.pop_btw, Curve.Little.ch_box (u := (I.a, I.d)) (v := (I.b, I.e)) (u' := (I.a, x)) (v' := p) ⟨le_rfl, h1⟩ ⟨i2, i4⟩]
    have e2 : WaveLIS.score (ptsOf W I D) p (I.b, z) = (ch (I.file W D) p (I.b, z) : ℤ) := by
      rw [pts_list hW]; unfold Curve.Little.listOf
      rw [← PaperText.Below.ch_eq_score inj, Curve.Little.pop_btw, Curve.Little.ch_box (u := (I.a, I.d)) (v := (I.b, I.e)) (u' := p) (v' := (I.b, z)) ⟨i1, i3⟩ ⟨le_rfl, h3⟩]
    have e3 := trans_tr hW D h1 h2 h3 (I := I)
    show legFirst (ptsOf W I D) I.a (bare ps).mk' (Om W.n) x (i + 1) + legSecond (ptsOf W I D) I.b (bare ps).mk' (Om W.n) (i + 1) z = _
    unfold legFirst legSecond
    rw [mk, if_pos p1, if_pos p2, e1, e2, e3]
    exact_mod_cast e

/-- The points of a span at the birth. -/
theorem filter_span (hW : W.Ok b) (D : ℕ) {l w : ℤ} (h1 : I.d ≤ l) (h2 : w ≤ I.e) : (ptsOf W I D).filter (fun q => decide (l < q.2 ∧ q.2 ≤ w)) = pl (span (I.file W D) I.a I.b l w) := by
  rw [pts_list hW]; exact Curve.Little.band_span hW D h1 h2

/-- The numbers `χ` as the program has them. -/
def chis (W : Truth) : List ℕ := List.ofFn W.χ

/-- The layers of a rectangle at the birth, `H` its largest score. -/
noncomputable def layersOf (W : Truth) (I : Place) (u : ℕ) (l w : ℤ) : List (List PaperText.Below.Pt) :=
  (chis W).map fun c => BelowHalf.layer (Sample.bins W.n) (tr (I.file W u) I.a I.b l w) (pl (span (I.file W u) I.a I.b l w)) (1 + c % tr (I.file W u) I.a I.b l w)

theorem layersOf_eq (hW : W.Ok b) {l w : ℤ} (h1 : I.d ≤ l) (h2 : w ≤ I.e) : (BelowHalf.layersS (Sample.bins W.n) (chis W) ((ptsOf W I u).filter fun q => decide (l < q.2 ∧ q.2 ≤ w))).val.2 = layersOf W I u l w := by
  have inj := (Curve.Little.file_each hW I u).slotInj
  rw [filter_span hW u h1 h2, (BelowHalf.layersS_spec (PaperText.Below.span_sorted inj) _).2, PaperText.Below.lis_span inj]
  rfl

theorem layersOf_length (hW : W.Ok b) (l w : ℤ) : (layersOf W I u l w).length = Curve.Sample.draws b W.n := by
  unfold layersOf chis; rw [List.length_map, List.length_ofFn, hW.layers]

open Classical in
/-- **lem:dense for a rectangle**: `V ≤ Λ`, `M · events ≤ V`, and the loss at the inner corner is at most `2Λ/M`. -/
theorem cell_dense (hW : W.Ok b) (hI : I.Ok W) (h : u ≤ D) (hD : D ≤ W.es.length) {t : Term} (box : I.d ≤ t.X₀ ∧ t.X₁ < t.C₀ ∧ t.C₁ ≤ I.e)
    (pos : 1 ≤ tr (I.file W u) I.a I.b t.X₀ t.C₁) (few : Sample.bins W.n * (I.own W u D).length ≤ tr (I.file W u) I.a I.b t.X₀ t.C₁)
    (loss : Sample.bins W.n * tr (I.file W u) I.a I.b t.X₀ t.C₁ ≤ Sample.bins W.n * tr (I.file W u) I.a I.b t.X₁ t.C₀ + 2 * tr (I.file W u) I.a I.b t.X₀ t.C₁) :
    Dense W I ((layersOf W I u t.X₀ t.C₁).map bare) t D := by
  intro x z hx hz
  obtain ⟨b1, b2, b3⟩ := box
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨z1, z2⟩ := hz
  have hl := hI.labels
  have inj := (Curve.Little.file_each hW I u).slotInj
  have key := hW.dense ⟨I.g, u, D, I.a, I.b, t.X₀, t.C₁⟩ ⟨⟨h, hD⟩, hI.slab, ⟨hl.1.trans b1, b3.trans hl.2.2⟩, pos, (Nat.mul_le_mul_left _ (box_own b1 b3)).trans few⟩ x z x1 (by omega) z2
    (loss.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((PaperText.Below.tr_mono_start x2).trans (PaperText.Below.tr_mono_end z1))) _))
  have key' : Curve.Text.L W.n ^ 3 * Sample.missing (Sample.bins W.n) W.χ (I.file W u) (I.file W D) I.a I.b t.X₀ t.C₁ x z < W.Q := by
    have : Curve.Text.L W.n = PaperText.Below.bits W.n := by unfold Curve.Text.L; rfl
    rw [this]; exact key
  rw [List.length_map, layersOf_length hW, ← hW.layers]
  refine le_trans (Nat.mul_le_mul_left _ ?_) key'.le
  unfold layersOf chis
  rw [List.countP_map, List.countP_map, List.countP_eq_length_filter, List.ofFn_eq_map, List.filter_map, List.length_map]
  unfold Sample.missing
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  refine Finset.card_le_card fun q hq => ?_
  rw [List.mem_toFinset, List.mem_filter] at hq
  rw [Finset.mem_filter]
  refine ⟨mem_univ _, fun hit => ?_⟩
  have h2 := hq.2
  simp only [Function.comp, decide_eq_true_eq] at h2
  refine h2 (cell_hits hW (A := Sample.drawn (Sample.bins W.n) (I.file W u) I.a I.b t.X₀ t.C₁ (W.χ q)) (Curve.Little.layer_same inj _ _) (fun p hp => ?_) (b1.trans x1) (by omega) (z2.trans b3) hit)
  obtain ⟨-, u1, u2⟩ := PaperText.Below.mem_btw.1 (Curve.Sample.mem_layer hp).1
  have u1' : I.a < p.1 := u1.1
  have u1'' : t.X₀ < p.2 := u1.2
  have u2' : p.1 ≤ I.b := u2.1
  have u2'' : p.2 ≤ t.C₁ := u2.2
  exact ⟨⟨u1'.le, u2'⟩, b1.trans u1''.le, u2''.trans b3⟩

end RangeLIS.Short
