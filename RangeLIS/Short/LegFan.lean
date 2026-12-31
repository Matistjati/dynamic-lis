import RangeLIS.Short.LegCutMain

/-!
# Short proof, leg calculations, 6: all groups of a calculation

**Paper:** `sec:sizes`, `lem:units` (b), (c) for one calculation: a point and an event lie in one group.

`partG f`: what is given to the group `f + 1`.  `part_inside`: it can be used (`Inside`).  `fan k`: all groups after `k` commands, as the programs keep them.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Ind.Tall (pop_count)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {ω K h k b : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {src : List PaperText.Below.Pt} {i₀ i₁ : ℤ} {leg : Bool}

/-- What is given to the group `f + 1`. -/
noncomputable def partG (W : Truth) (r : Life) (C : CalcData) (leg : Bool) (f : ℕ) : Given := (seatGivenT r.G C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) leg).val

theorem partG_eq (f : ℕ) : partG W r C leg f = ⟨r.G.N, r.G.sd, C.slab r.G.I (f + 1), ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀,
    if leg then (r.G.src.drop (C.fst (f + 1) - r.G.i₀).toNat).take (C.fst f - C.fst (f + 1)).toNat else [], C.fst (f + 1), 0, 0⟩ := by
  unfold partG seatGivenT; cases leg <;> rfl

theorem slab_own {J : Place} {a' b' : ℤ} (h : J.a ≤ a') (h' : b' ≤ J.b) {D₀ u t : ℕ} : ((⟨J.g, a', b', J.d, J.e, D₀⟩ : Place).own W u t).length ≤ (J.own W u t).length := by
  unfold Place.own
  refine (List.monotone_filter_right _ fun v hv => ?_).length_le
  rw [decide_eq_true_eq] at hv ⊢
  exact ⟨lt_of_le_of_lt h hv.1, hv.2.1.trans h', hv.2.2⟩

theorem slab_in (H : CutDone W r.G.I r.G.N.g src i₀ i₁ leg C Zs) {f : ℕ} (hf : f < C.t) : r.G.I.a ≤ C.cut f ∧ C.cut (f + 1) ≤ r.G.I.b ∧ C.cut f ≤ C.cut (f + 1) := by
  obtain ⟨-, ⟨c1, c2⟩, c3⟩ := H.cuts
  have up : ∀ j, j ≤ C.t → C.cut 0 ≤ C.cut j := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun h => (ih (by omega)).trans (c3 j (by omega))
  have down : ∀ j, ∀ i ≤ C.t, C.t - i = j → C.cut i ≤ C.cut C.t := fun j => by
    induction j with
    | zero => intro i h1 h2; rw [show i = C.t by omega]
    | succ j ih => exact fun i h1 h2 => (c3 i (by omega)).trans (ih (i + 1) (by omega) (by omega))
  exact ⟨c1 ▸ up f hf.le, c2 ▸ down _ (f + 1) hf rfl, c3 f hf⟩

/-- **Each group can be used.** -/
theorem part_inside (R : r.Ok W E) (U : InUnit h W r) (g1 : 1 ≤ r.G.N.g) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) {f : ℕ} (hf : f < C.t) : Inside W E h r (partG W r C leg f) := by
  obtain ⟨s1, s2, s3⟩ := slab_in H hf
  have pl := R.right.place
  have srcs : (partG W r C leg f).src.Sublist r.G.src := by
    rw [partG_eq]
    cases leg
    · exact List.nil_sublist _
    · exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have where_ : ∀ v ∈ (partG W r C leg f).src, C.cut f ≤ v.1 ∧ v.1 ≤ C.cut (f + 1) := by
    intro v hv
    cases leg with
    | false => rw [partG_eq] at hv; cases hv
    | true =>
      rw [partG_eq] at hv
      simp only [ite_true] at hv
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hv
      rw [List.length_take, List.length_drop] at hj
      rw [List.getElem_take, List.getElem_drop] at e
      obtain ⟨-, S⟩ := H.sorts rfl
      obtain ⟨⟨b1, b2⟩, b3⟩ := S (f + 1) (by omega) hf
      have jl : (C.fst (f + 1) - r.G.i₀).toNat + j < r.G.src.length := by omega
      have e' : r.G.src.getD ((C.fst (f + 1) - r.G.i₀).toNat + j) (0, 0) = v := by rw [List.getD_eq_getElem _ _ jl]; exact e
      refine ⟨?_, by rw [← e']; exact (b3 _ jl).1 (by push_cast; omega)⟩
      rcases Nat.eq_zero_or_pos f with rfl | f1
      · rw [H.cuts.2.1.1]; exact (R.right.srcs.1 v (srcs.subset hv)).1.1
      · obtain ⟨-, b4⟩ := S f f1 hf.le
        have := (b4 _ jl).not.1 (by push_cast; omega)
        rw [e'] at this; omega
  have fits : (partG W r C leg f).Fits W r.G.I.D₀ r.G := by
    refine ⟨by rw [partG_eq], by rw [partG_eq]; exact R.right.seed, by rw [partG_eq]; rfl, ?_, by rw [partG_eq], ⟨fun v hv => ⟨?_, ?_⟩, R.right.srcs.2.sublist srcs⟩, ?_, fun v hv => ?_⟩
    · rw [partG_eq]; exact ⟨⟨pl.slab.1.trans s1, s3, s2.trans pl.slab.2.2⟩, pl.labels, pl.birth⟩
    · have := where_ v hv; rw [partG_eq]; exact this
    · have := (R.right.srcs.1 v (srcs.subset hv)).2; rw [partG_eq]; exact this
    · have e : (partG W r C leg f).N = r.G.N := by rw [partG_eq]
      rw [e]; exact (Nat.mul_le_mul_left _ srcs.length_le).trans R.right.few
    · rw [partG_eq] at hv
      unfold toward CalcData.slab at hv
      simp only [ite_true] at hv
      split_ifs at hv with q
      · exact ⟨lt_of_le_of_lt s1 q.1, q.2.1.trans s2, q.2.2⟩
      · cases hv
  refine ⟨R, fits, fun D h1 h2 => ?_⟩
  have h1 : r.G.I.D₀ ≤ D := by rw [fits.born] at h1; exact h1
  rw [show (partG W r C leg f).N = r.G.N by rw [partG_eq]]
  refine cap_mono U.2 ?_
  have z : ((partG W r C leg f).I.pop W r.G.I.D₀).card ≤ (r.G.Z.length + r.G.N.g - 1) / r.G.N.g := by
    have hz := H.pieces f (Zs[f]'(by rw [H.len]; exact hf)) (List.getElem?_eq_getElem _)
    have := H.small _ (List.getElem_mem (show f < Zs.length by rw [H.len]; exact hf))
    rw [hz, Clock.pts_len] at this
    rw [R.right.list, partG_eq]; exact this
  have o : ((partG W r C leg f).I.own W r.G.I.D₀ D).length ≤ lifetime W.n r.G.N.S r.G.x := by
    refine le_trans ?_ U.1
    rw [partG_eq]
    refine (slab_own (J := r.G.I) s1 s2).trans ?_
    rw [Place.own_split (I := r.G.I) h1 h2, List.length_append]; omega
  exact (pop_count R.truth h1).trans (Nat.add_le_add z o)

end RangeLIS.Short
