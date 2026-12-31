import RangeLIS.Short.CrossPlay
import RangeLIS.Short.CrossSide

/-!
# Short proof: the matrices of the parts are those of the unit

**Paper:** `sec:sizes`, `sec:periods` ("it depends only on the points of its span").

On the entries of a rectangle the scores of the smaller range of heights are those of the unit: `trans_box`, `second_box`, `first_box`; the first legs are second legs in the turned grid (`first_mirror`).  `seen_box`, `seen_turn`: all parts of a rectangle hear the same number of events.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS (score)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Curve (legFirst legSecond full Entry)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term)

variable {W : Truth} {r : Life} {E : Env} {t : Term} {ps : List PaperText.Below.Pt} {b u D : ℕ}

/-- The part of the heights keeps all points of a range inside it. -/
theorem score_box (hW : W.Ok b) {I : Place} (h1 : I.d ≤ t.X₀) (h2 : t.C₁ ≤ I.e) {v w : PaperText.Below.Pt} (hv : I.a ≤ v.1 ∧ t.X₀ ≤ v.2) (hw : w.1 ≤ I.b ∧ w.2 ≤ t.C₁) :
    score (ptsOf W (boxPlace I t) D) v w = score (ptsOf W I D) v w := by
  rw [score_self' hW v w (I := boxPlace I t)]
  refine (score_pop hW (Curve.Ind.Tall.pop_single hW (boxPlace I t) D) fun c c1 c2 => ?_).symm
  rw [Curve.Ind.Logs.mem_pop, Curve.Ind.Logs.mem_pop]
  show (c ∈ I.file W D ∧ _) ↔ c ∈ I.file W D ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ t.X₀ < c.2 ∧ c.2 ≤ t.C₁
  refine and_congr_right fun _ => ⟨fun h => ⟨h.1, by omega, by omega⟩, fun h => ⟨h.1, by omega, by omega⟩⟩

theorem trans_box (hW : W.Ok b) {I : Place} (h1 : I.d ≤ t.X₀) (h2 : t.C₁ ≤ I.e) (hab : I.a ≤ I.b) {x z : ℤ} (hx : t.X₀ ≤ x) (hz : z ≤ t.C₁) : transAt W (boxPlace I t) D x z = transAt W I D x z := by
  unfold transAt transfer
  split_ifs
  · exact score_box hW h1 h2 ⟨le_rfl, hx⟩ ⟨le_rfl, hz⟩
  · rfl

/-- The pivot `p` as a source. -/
theorem source_bare {p : ℤ} (h1 : 1 ≤ p) : source' ps 1 p = (bare ps).mk' p := by
  unfold source'
  show ps.getD (p - 1).toNat (0, 0) = ps.toArray.getD (p - 1).toNat (0, 0)
  unfold Array.getD
  by_cases h : (p - 1).toNat < ps.length
  · rw [dif_pos (by rwa [List.size_toArray]), List.getD_eq_getElem _ _ h]; rfl
  · rw [dif_neg (by rwa [List.size_toArray]), List.getD_eq_default _ _ (by omega)]

theorem second_box (hW : W.Ok b) {I : Place} (h1 : I.d ≤ t.X₀) (h2 : t.C₁ ≤ I.e) {p z : ℤ} (hp : 1 ≤ p) (hm : I.a ≤ ((bare ps).mk' p).1 ∧ t.X₀ ≤ ((bare ps).mk' p).2) (hz : z ≤ t.C₁) :
    legSecond (ptsOf W I D) I.b (bare ps).mk' (Om W.n) p z = legsAt W (boxPlace I t) ps 1 D p z := by
  unfold legsAt legSecond
  rw [source_bare hp]
  split_ifs
  · exact (score_box hW h1 h2 hm ⟨le_rfl, hz⟩).symm
  · rfl

/-- The source `w + 1 - p` of the turned grid is the pivot `p`. -/
theorem source_mirror {X n p : ℤ} (h1 : 1 ≤ p) (h2 : p ≤ ps.length) : source' (ps.reverse.map fun q => (X - q.1, n - q.2)) 1 ((ps.length : ℤ) + 1 - p) = (X - ((bare ps).mk' p).1, n - ((bare ps).mk' p).2) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, p = i + 1 := ⟨(p - 1).toNat, by omega⟩
  have hi : i < ps.length := by omega
  rw [bare_get hi]
  unfold source'
  have e : ((ps.length : ℤ) + 1 - (i + 1) - 1).toNat = ps.length - 1 - i := by omega
  have hj : ps.length - 1 - i < (ps.reverse.map fun q => (X - q.1, n - q.2)).length := by rw [List.length_map, List.length_reverse]; omega
  rw [e, List.getD_eq_getElem _ _ hj, List.getElem_map, List.getElem_reverse]
  have : ps.length - 1 - (ps.length - 1 - i) = i := by omega
  simp only [this]

/-- **First legs from the calculation in the turned grid.** -/
theorem first_mirror (h : r.Ok W E) (hb : InUnitBox r t) {x p : ℤ} (h1 : 1 ≤ p) (h2 : p ≤ ps.length) (hm : ((bare ps).mk' p).1 ≤ r.G.I.b ∧ ((bare ps).mk' p).2 ≤ t.C₁) (hx : t.X₀ ≤ x) :
    legFirst (ptsOf W r.G.I D) r.G.I.a (bare ps).mk' (Om W.n) x p = turnM ps.length W.n (legsAt W (fstG r.G t ps).I (fstG r.G t ps).src 1 D) x p := by
  have e1 : legFirst (ptsOf W r.G.I D) r.G.I.a (bare ps).mk' (Om W.n) x p = legFirst (ptsOf W (boxPlace r.G.I t) D) (boxPlace r.G.I t).a (bare ps).mk' (Om W.n) x p := by
    unfold legFirst
    split_ifs
    · exact (score_box h.truth hb.lo hb.hi ⟨le_rfl, hx⟩ hm).symm
    · rfl
  rw [e1, turn_legs h.truth, ← fst_place (ps := ps) h]
  unfold turnM legsAt legSecond
  have sd := h.right.seed
  have e2 : source' (fstG r.G t ps).src 1 ((ps.length : ℤ) + 1 - p) = ((W.X : ℤ) - ((bare ps).mk' p).1, (W.n : ℤ) - ((bare ps).mk' p).2) := by
    rw [← source_mirror h1 h2]
    unfold fstG; rw [sd]; rfl
  beta_reduce
  rw [e2]

/-! ### Events -/

theorem seen_box {I : Place} (h1 : I.d ≤ t.X₀) (h2 : t.C₁ ≤ I.e) (u D : ℕ) : ((boxPlace I t).own W u D).length = seen W I u D t.X₀ t.C₁ := by
  unfold seen Place.own
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun v _ => ?_
  rw [← Bool.decide_and]
  refine decide_eq_decide.2 ?_
  show (I.a < v.c.1 ∧ v.c.1 ≤ I.b ∧ t.X₀ < v.c.2 ∧ v.c.2 ≤ t.C₁) ↔ _ ∧ (I.a < v.c.1 ∧ v.c.1 ≤ I.b ∧ I.d < v.c.2 ∧ v.c.2 ≤ I.e)
  constructor
  · rintro ⟨a1, a2, a3, a4⟩; exact ⟨⟨a3, a4⟩, a1, a2, by omega, by omega⟩
  · rintro ⟨⟨a3, a4⟩, a1, a2, -, -⟩; exact ⟨a1, a2, a3, a4⟩

theorem seen_turn (h : r.Ok W E) (hb : InUnitBox r t) (u D : ℕ) : ((fstG r.G t ps).I.own W u D).length = seen W r.G.I u D t.X₀ t.C₁ := by
  rw [fst_place h, ← seen_box hb.lo hb.hi]
  exact Curve.Ind.Place.own_turn W _ u D

theorem seen_le (I : Place) (u D : ℕ) (x y : ℤ) : seen W I u D x y ≤ (I.own W u D).length := List.length_filter_le _ _

end RangeLIS.Short
