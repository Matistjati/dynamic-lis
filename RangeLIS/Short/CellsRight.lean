import RangeLIS.Short.CellsRows

/-!
# Short proof: the rectangles of a crossing unit are right

**Paper:** lem:cells with the threshold `V = 2 M S g x`, eq:pivots, eq:quota, lem:dense.

`cellOf`: what the program makes of one term of the partition; `cell_ok`: it satisfies `Cell.Ok`.
| words of the text | here |
|---|---|
| "it is used only until its age is `u x`", `u = ⌊S/M⌋` | `few`: `M · events ≤ S x` |
| "`Λ ≥ V`, so `u x ≤ δ Λ`" | `big_few` |
| "`W ≤ M m_*/Λ ≤ S/(2g)`" | `narrow_layer` |
| "the scores of the low rectangle are below `2V`, and later at most `5 M S g x`" | field `low` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (tr span pl)
open RangeLIS.Curve.Sample (bins)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf (Crossing strip crossS)
open Pass (Term)

variable {W : Truth} {b : ℕ} {r : Life} {E : Env}

/-- The points of a rectangle at the birth. -/
noncomputable def cellPts (W : Truth) (I : Place) (t : BelowHalf.Term) : List PaperText.Below.Pt := (ptsOf W I I.D₀).filter fun q => decide (t.l < q.2 ∧ q.2 ≤ t.w)

/-- One term of the partition as a rectangle with its layers. -/
noncomputable def cellOf (W : Truth) (I : Place) (t : BelowHalf.Term) : Cell :=
  ⟨⟨t.l, t.h, t.v, t.w⟩, if t.kind.isHigh then some (layersOf W I I.D₀ t.l t.w) else none, (rowsT t.h (cellPts W I t)).val, (cellPts W I t).length⟩

theorem cellOfT_val (hW : W.Ok b) {I : Place} {t : BelowHalf.Term} (h1 : I.d ≤ t.l) (h2 : t.w ≤ I.e) : (cellOfT (bins W.n) (chis W) (ptsOf W I I.D₀) t).val = cellOf W I t := by
  unfold cellOf
  rw [← layersOf_eq hW h1 h2]
  unfold cellOfT cellPts
  by_cases h : t.kind.isHigh <;> simp [h]

/-- The numbers of a unit that are used in the sizes. -/
structure Unit (r : Life) (W : Truth) : Prop where
  S1 : 1 ≤ r.G.N.S
  g1 : 1 ≤ r.G.N.g
  x1 : 1 ≤ r.G.x
  mass : r.G.Z.length ≤ r.G.N.S ^ 2 * r.G.x
  few : bins W.n * (r.G.I.own W r.G.I.D₀ r.now).length ≤ r.G.N.S * r.G.x

theorem size_ge {S m : ℕ} (hS : 1 ≤ S) : m ≤ S ^ 2 * sizeOf S m := by
  have h0 : 0 < S ^ 2 := by positivity
  have h1 := Nat.div_add_mod (m + S ^ 2 - 1) (S ^ 2)
  have h2 := Nat.mod_lt (m + S ^ 2 - 1) h0
  have h3 : S ^ 2 * ((m + S ^ 2 - 1) / S ^ 2) ≤ S ^ 2 * sizeOf S m := Nat.mul_le_mul_left _ (le_max_right _ _)
  omega

theorem unit_of (h : r.Ok W E) (hx : r.G.x = sizeOf r.G.N.S r.G.Z.length) (q : r.Quota W) : Unit r W := by
  have z := h.nums.2
  have M1 := Curve.Sample.bins_pos E.n
  have g1 : 1 ≤ r.G.N.g := by have := z.g16; omega
  have S1 : 1 ≤ r.G.N.S := le_trans (Nat.mul_pos M1 (by positivity)) z.bins
  refine ⟨S1, g1, by rw [hx]; exact le_max_left _ _, by rw [hx]; exact size_ge S1, ?_⟩
  calc _ ≤ bins W.n * lifetime W.n r.G.N.S r.G.x := Nat.mul_le_mul_left _ q
    _ = bins W.n * (r.G.N.S / bins W.n) * r.G.x := by unfold lifetime; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem own_mono (W : Truth) (I : Place) {u D D' : ℕ} (h : u ≤ D) (h' : D ≤ D') : (I.own W u D).length ≤ (I.own W u D').length := by
  rw [Place.own_split h h', List.length_append]; omega

section
variable (h : r.Ok W E) (U : Unit r W) {ts : List BelowHalf.Term}
  (C : Crossing (strip (ptsOf W r.G.I r.G.I.D₀) r.G.I.a r.G.I.b) (bins W.n) (2 * r.G.N.S * r.G.N.g * r.G.x) r.G.I.d r.G.mid r.G.I.e ts) {t : BelowHalf.Term} (ht : t ∈ ts)
include h U C ht

theorem cell_scores : (t.kind = .low → tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w < 2 * (bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x))) ∧
    (t.kind = .high → bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x) ≤ tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w ∧
      bins W.n * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w ≤ bins W.n * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.h t.v + 2 * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w) := by
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := C.shape t ht
  have e1 : strip (ptsOf W r.G.I r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w = (tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w : ℤ) := by
    rw [pts_list h.truth]; exact Curve.Little.strip_list h.truth _ b1 b6
  have e2 : strip (ptsOf W r.G.I r.G.I.D₀) r.G.I.a r.G.I.b t.h t.v = (tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.h t.v : ℤ) := by
    rw [pts_list h.truth]; exact Curve.Little.strip_list h.truth _ (b1.trans b2) (b5.trans b6)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := C.low t ht k
    rw [e1] at this; exact_mod_cast this
  · obtain ⟨g1, g2⟩ := C.high t ht k
    rw [e1] at g1 g2; rw [e2] at g2
    refine ⟨by exact_mod_cast g1, ?_⟩
    have : (bins W.n * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w : ℤ) ≤ bins W.n * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.h t.v + 2 * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w := by
      rw [mul_sub] at g2; linarith
    exact_mod_cast this

/-- **One rectangle is right.**  `edge`: the low rectangle touches the divider. -/
theorem cell_ok (list : r.G.Z = ptsOf W r.G.I r.G.I.D₀) {ω : ℕ} (h1 : Curve.Sample.draws b W.n ≤ ω) (h1' : 1 ≤ Curve.Sample.draws b W.n) (h2 : 2 * bins W.n ≤ ω) (hb : E.b = b)
    (edge : t.kind = .low → t.h = r.G.mid - 1 ∧ t.v = r.G.mid) : (cellOf W r.G.I t).Ok W r ω := by
  subst hb
  have hW := h.truth
  have R := h.right
  have M1 := Curve.Sample.bins_pos W.n
  obtain ⟨k0, b1, b2, b3, b4, b5, b6⟩ := C.shape t ht
  obtain ⟨sl, sh⟩ := cell_scores h U C ht
  obtain ⟨S1, g1, x1, mass, few⟩ := U
  have drift : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D t.l t.w ≤ (tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w + (r.G.I.own W r.G.I.D₀ r.now).length : ℕ) := fun D d1 d2 => by
    rw [trans_tr hW D b1 (by omega) b6]
    exact_mod_cast (tr_drift hW d1 b1 b6).trans (Nat.add_le_add_left (own_mono W _ d1 d2) _)
  have small : (r.G.I.own W r.G.I.D₀ r.now).length ≤ bins W.n * r.G.N.S * r.G.N.g * r.G.x :=
    calc _ ≤ bins W.n * (r.G.I.own W r.G.I.D₀ r.now).length := Nat.le_mul_of_pos_left _ M1
      _ ≤ 1 * r.G.N.S * 1 * r.G.x := by linarith
      _ ≤ _ := by gcongr
  have kind : ∀ {ls}, (cellOf W r.G.I t).layers = some ls → t.kind = .high ∧ ls = layersOf W r.G.I r.G.I.D₀ t.l t.w := fun {ls} e => by
    have e : (if t.kind.isHigh then some (layersOf W r.G.I r.G.I.D₀ t.l t.w) else none) = some ls := e
    cases hk : t.kind <;> rw [hk] at e
    · cases e
    · cases e
    · exact ⟨rfl, (Option.some.inj e).symm⟩
  have eqp : cellPts W r.G.I t = pl (span (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w) := filter_span hW _ b1 b6
  have pcard : (cellPts W r.G.I t).length = (span (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w).card := by rw [eqp, PaperText.Below.pl_length]
  have ple : (cellPts W r.G.I t).length ≤ r.G.Z.length := by rw [list]; exact List.length_filter_le _ _
  have fine := pts_fine (I := r.G.I) (u := r.G.I.D₀) hW
  have fewΛ : t.kind = .high → (r.G.I.own W r.G.I.D₀ r.now).length ≤ tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w ∧ bins W.n * (r.G.I.own W r.G.I.D₀ r.now).length ≤ tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w := fun k => by
    have h3 : bins W.n * r.G.N.S * r.G.N.g * r.G.x ≤ bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x) := by nlinarith [Nat.zero_le (bins W.n * r.G.N.S * r.G.N.g * r.G.x)]
    refine ⟨small.trans (h3.trans (sh k).1), few.trans (le_trans ?_ (h3.trans (sh k).1))⟩
    calc r.G.N.S * r.G.x = 1 * r.G.N.S * 1 * r.G.x := by ring
      _ ≤ _ := by gcongr
  refine ⟨⟨⟨b1, b2, b3⟩, b4, b5, b6⟩, fun e => ?_, fun ls e => ?_, fun ls e ps hp => ?_, fun ls e D d1 d2 => ?_, fun ls e => ?_, ?_, ?_⟩
  · have k : t.kind = .low := by
      have e : (if t.kind.isHigh then some (layersOf W r.G.I r.G.I.D₀ t.l t.w) else none) = none := e
      cases hk : t.kind
      · exact absurd hk k0
      · rfl
      · rw [hk] at e; cases e
    refine ⟨edge k, fun D d1 d2 => (drift D d1 d2).trans ?_⟩
    have := sl k
    have e3 : 2 * (bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x)) = 4 * (bins W.n * r.G.N.S * r.G.N.g * r.G.x) := by ring
    have e4 : 5 * bins W.n * r.G.N.S * r.G.N.g * r.G.x = 5 * (bins W.n * r.G.N.S * r.G.N.g * r.G.x) := by ring
    rw [e4]
    exact_mod_cast (by omega : _ ≤ 5 * (bins W.n * r.G.N.S * r.G.N.g * r.G.x))
  · obtain ⟨-, rfl⟩ := kind e
    rw [layersOf_length hW]; exact ⟨h1', h1⟩
  · obtain ⟨k, rfl⟩ := kind e
    obtain ⟨m1, m2, m3, m4⟩ := layer_marks hW hp
    refine ⟨?_, m1, m2, m3⟩
    have h3 : ps.length * (bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x)) ≤ bins W.n * (r.G.N.S ^ 2 * r.G.x) :=
      (Nat.mul_le_mul_left _ (sh k).1).trans (m4.trans (Nat.mul_le_mul_left _ (pcard ▸ ple.trans mass)))
    refine Nat.le_of_mul_le_mul_left (?_ : bins W.n * r.G.N.S * r.G.x * (2 * r.G.N.g * ps.length) ≤ bins W.n * r.G.N.S * r.G.x * r.G.N.S) (Nat.mul_pos (Nat.mul_pos M1 S1) x1)
    calc _ = ps.length * (bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x)) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  · obtain ⟨k, rfl⟩ := kind e
    have pos : 1 ≤ bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x) := Nat.mul_pos M1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos S1) g1) x1)
    have hv : t.h < t.v := by omega
    have few' := (Nat.mul_le_mul_left (bins W.n) (own_mono W r.G.I d1 d2)).trans (fewΛ k).2
    have key := cell_dense hW R.place d1 (d2.trans R.span.2) (t := ⟨t.l, t.h, t.v, t.w⟩) ⟨b1, hv, b6⟩ (pos.trans (sh k).1) few' (sh k).2
    exact key
  · obtain ⟨k, rfl⟩ := kind e
    have big : r.G.N.S ≤ bins W.n * (2 * r.G.N.S * r.G.N.g * r.G.x) := by
      calc r.G.N.S = 1 * (1 * r.G.N.S * 1 * 1) := by ring
        _ ≤ _ := by gcongr; norm_num
    refine ⟨_, (big.trans (sh k).1).trans (Nat.le_add_right _ _), drift, fun ps hp => ?_⟩
    obtain ⟨-, -, -, m4⟩ := layer_marks hW hp
    calc _ ≤ ps.length * (2 * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w) := Nat.mul_le_mul_left _ (by have := (fewΛ k).1; omega)
      _ = 2 * (ps.length * tr (r.G.I.file W r.G.I.D₀) r.G.I.a r.G.I.b t.l t.w) := by ring
      _ ≤ 2 * (bins W.n * (cellPts W r.G.I t).length) := by rw [pcard]; exact Nat.mul_le_mul_left _ m4
      _ = 2 * bins W.n * (cellPts W r.G.I t).length := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  · obtain ⟨q1, q2⟩ := rowsT_spec (X₀ := t.l) (X₁ := t.h) b2 (ps := cellPts W r.G.I t) (((List.filter_sublist).map _).nodup fine.2) fun q hq => (of_decide_eq_true (List.mem_filter.1 hq).2).1
    refine ⟨q1, fun x => (q2 x).trans (and_congr_right fun hx => or_congr_right ⟨fun ⟨q, hq, e⟩ => ⟨q, Clock.mem_pts.1 (List.mem_filter.1 hq).1, e⟩, fun ⟨q, hq, e⟩ => ⟨q, List.mem_filter.2 ⟨Clock.mem_pts.2 hq, decide_eq_true ?_⟩, e⟩⟩)⟩
    omega
  · constructor
    · refine le_of_eq ?_
      show _ = (cellPts W r.G.I t).length
      unfold cellPts
      rw [← List.toFinset_card_of_nodup (fine.2.of_map.filter _)]
      congr 1; ext q
      rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Clock.mem_pts, decide_eq_true_eq]
      exact Iff.rfl
    · have h4 := Clock.pts_few (J := r.G.I) (D := r.G.I.D₀) hW R.place.labels.2.1
      have h5 := R.place.labels
      rw [← list] at h4
      show (cellPts W r.G.I t).length ≤ _
      omega
end

end RangeLIS.Short
