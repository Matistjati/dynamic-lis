import RangeLIS.Machine.BelowSafeDualRows

/-!
# One maximum fits into words (3): one change

The parts of `Dual.edit` after the changed maxima are known; `edit_safe` in `BelowSafeDual.lean` puts them together.

* `fresh_safe`, `moved_safe`, `candidate_safe`, `place_safe`: the new minimizers and the new witness.
* `below_safe`, `above_safe`: the rows with a minimizer beside the changed arguments. `addTwo_safe`: one more on two intervals.
* `start_safe'`: the first version.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask.Max

open RangeLIS RangeLIS.BelowHalf Steps
open BlocksSafe (Far Top far_top far_pos fit fit_abs)
open C.RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Store (Cold Node Vec)

variable {σ : Setting} {Y V C₀ O : ℤ} {B : Dual.Base} {R' : Dual.Roots} {M M' : ℤ → ℤ → Steps ℤ} {E : Dual.Event} {d0 d1 d3 d5 d7 e0 e1 : ℤ → Prop} {d2 d4 d6 d8 dM dM' e2 : ℤ → ℤ → Prop}

/-- **The first version.** -/
theorem start_safe' (R : Space σ Y V) (h1 : |B.lo| ≤ Y + 2) (h2 : |B.hi| ≤ Y + 2) (h3 : |B.x0| ≤ Y + 2) (h4 : |B.x1| ≤ Y + 2) : Dual.start.Safe σ B d0 d1 d2 d3 d4 d5 d6 d7 d8 := by
  have r := room R
  have : ∀ {x : ℤ}, |x| ≤ Y + 2 → |x| ≤ Far σ := fun h => h.trans (by omega)
  exact ⟨start_safe (this h1) (this h2), start_safe (this h3) (this h4), start_safe (this h1) (this h2), start_safe (this h1) (this h2)⟩

/-! ### The new minimizers -/

/-- Only arguments between `a` and `e` are asked. -/
theorem pick_safe {f : ℤ → Steps ℤ} {df : ℤ → Prop} (hf : ∀ x, df x) (a e w v : ℤ) (cs : List ℤ) : Dual.pick.Safe σ f a e w v cs df :=
  ⟨fun _ _ _ _ _ => True, trivial, fun _ _ _ _ _ _ => ⟨fun _ _ _ _ => hf _, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩⟩

section Fresh

variable {g u : ℤ → Steps ℤ} {dg du : ℤ → Prop} {J : ℤ × ℤ} (R : Space σ Y V) (nM : ∀ z x, |(M z x).val| ≤ V) (hg : ∀ x, dg x) (ng : ∀ x, |(g x).val| ≤ V) (hM : ∀ z x, |z| ≤ Y + 2 → dM z x)
  (hB : B.Small C₀) (hV : C₀ + 2 ≤ V) (h0 : ∀ z, |z| ≤ Y + 2 → d0 z) (hu : ∀ z, |z| ≤ Y + 2 → du z) (nu : ∀ z, |(u z).val| ≤ V - 2) (hE : EventSafe Y V E e0 e1 e2) (hJ : |J.1| ≤ V + 1 ∧ |J.2| ≤ V + 1)
include R nM hg ng hM hB hV h0 hu nu hE hJ

/-- **The minimizers of a row in the new version.** -/
theorem fresh_safe {z : ℤ} (hz : |z| ≤ Y + 2) : Dual.fresh.Safe σ B M g u E J z d0 d1 d2 d3 d4 d5 d6 d7 d8 dM dg du e0 e1 e2 := by
  have r := room R
  have j1 := abs_le.1 hJ.1; have j2 := abs_le.1 hJ.2
  obtain ⟨n1, n2⟩ := hE.rowsN z
  have w := (nu z).trans (show V - 2 ≤ V by omega)
  have gap : ∀ x, Dual.gapAt.Safe σ M g z x dM dg := fun x => gap_safe R nM hg ng (hM z x hz)
  refine ⟨hu z hz, h0 z hz, hE.rows z hz, ?_, fit_v R (by rw [abs_le]; omega), fit_v R (by rw [abs_le]; omega), ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact gap _
  · rintro _ rfl; exact fit_v R (by rw [abs_le] at *; omega)
  · rintro _ rfl; exact fit_v R (by rw [abs_le] at *; omega)
  · rintro _ rfl _ rfl _ rfl _ rfl; exact pick_safe gap _ _ _ _ _
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl
    exact span_safe R nM hg ng hM hB (by omega) h0 hz (Dual.pick_size _ _ _ (by have := hB.adm z; omega) (hB.x1.trans (by omega)) _ _ _ w)

/-- The old witness, moved to the nearest new minimizer. -/
theorem moved_safe {z : ℤ} (hz : |z| ≤ Y + 2) : Dual.moved.Safe σ (Dual.fresh B M g u E J) u z (fun x => Dual.fresh.Safe σ B M g u E J x d0 d1 d2 d3 d4 d5 d6 d7 d8 dM dg du e0 e1 e2) du := by
  refine ⟨fresh_safe R nM hg ng hM hB hV h0 hu nu hE hJ hz, hu z hz, ?_⟩
  rintro _ rfl
  have := (Dual.fresh_size (M := M) (E := E) (V := V) hB (by omega) g u J z ((nu z).trans (by omega))).2
  have r := room R
  exact fit_v R (by omega)

omit R nM hg ng hM h0 hu hE hJ in
theorem moved_near (z : ℤ) : |(Dual.moved (Dual.fresh B M g u E J) u z).val| ≤ V - 1 := by
  have a := Dual.fresh_size (M := M) (E := E) (V := V - 2) hB (by omega) g u J z (nu z)
  have b := nu z
  simp only [Dual.moved, val_bind, val_pure]
  rw [abs_le] at *; omega

end Fresh

/-- The eight values for a new witness. -/
theorem candidate_safe (R : Space σ Y V) (hE : EventSafe Y V E e0 e1 e2) {J : ℤ × ℤ} (hJ : |J.1| ≤ V + 1 ∧ |J.2| ≤ V + 1) (k : ℕ) {z : ℤ} (hz : |z| ≤ Y + 2) : Dual.candidate.Safe σ E J k z e0 e1 e2 := by
  have r := room R
  have j1 := abs_le.1 hJ.1; have j2 := abs_le.1 hJ.2
  obtain ⟨n1, n2⟩ := hE.rowsN z
  refine ⟨fun _ _ => fit_v R (by rw [abs_le]; omega), fun _ _ _ => fit_v R (by rw [abs_le]; omega), fun _ _ _ _ => hE.rows z hz, ?_, ?_⟩
  · rintro - - - - _ rfl - -; exact fit_v R (by rw [abs_le] at *; omega)
  · rintro - - - - _ rfl - - -; exact fit_v R (by rw [abs_le] at *; omega)

/-- **The new witness.** `w` is the moved witness, `e` the values. -/
theorem place_safe (R : Space σ Y V) (h : Ok Y V C₀ O B R' d0 d1 d2 d3 d4 d5 d6 d7 d8) {w : ℤ → Steps ℤ} {e : ℕ → ℤ → Steps ℤ} {dw : ℤ → Prop} {de : ℕ → ℤ → Prop} (hw : ∀ z, |z| ≤ Y + 2 → dw z)
    (nw : ∀ z, |(w z).val| ≤ V) (he : ∀ k z, |z| ≤ Y + 2 → de k z) (ks : List ℕ) : Dual.place.Safe σ B w e R'.u ks d0 d1 d2 d3 d4 d5 d6 d7 d8 dw de := by
  have r := room R
  have cV : C₀ + O ≤ V := by have := h.room; omega
  refine ⟨fun u _ => u.Fits O V ∧ Within Y u, ⟨h.fitsV.u, within h.ends.2.2.1⟩, ?_⟩
  rintro u ks ⟨hu, hv⟩
  have lo := h.base.lo; have hi := h.base.hi
  have firstN : ∀ p : ℤ → Steps Bool, (DynLIS.CubeBlock.K3.first B.lo B.hi p).val ≤ B.hi → |(DynLIS.CubeBlock.K3.first B.lo B.hi p).val| ≤ Y + 2 := fun p c => by
    have := (Dual.first_near p B.lo B.hi).1
    rw [abs_le] at *; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro k ks rfl
  · exact first_safe' (H := Y) r.2.2.1 (neg_le_of_abs_le lo) hi fun i a b => by
      have ii : |i| ≤ Y + 2 := by rw [abs_le] at *; omega
      exact ⟨hw i ii, he k i ii⟩
  · rintro _ rfl c; exact hw _ (firstN _ c)
  · rintro _ rfl - _ rfl; exact both_safe r.2.2.1 lo hi (fun i a => hw i (by omega)) fun i a => hw i (by omega)
  · rintro _ rfl - _ rfl _ rfl
    exact set_safe r.1 h.small.u cV hu hv _ ((both_near _ _ lo hi).2.trans (by omega)) (nw _) fun a b _ _ => h.cold.u' a b
  · rintro _ rfl - _ rfl _ rfl _ rfl; exact ⟨Vec.set_size h.small.u cV hu _ _ (nw _), hv⟩
  · rintro _ rfl -; exact ⟨hu, hv⟩

/-! ### Rows with a minimizer beside the changed arguments -/

section Beside

variable (R : Space σ Y V) (h : Ok Y V C₀ O B R' d0 d1 d2 d3 d4 d5 d6 d7 d8) (hE : EventSafe Y V E e0 e1 e2) {I : ℤ → Steps (ℤ × ℤ)} {dI : ℤ → Prop} (hI : ∀ z, |z| ≤ Y + 2 → dI z)
include R h

theorem below_near (k l : ℤ) : |(Dual.below B I E k l).val.1| ≤ V + 1 ∧ |(Dual.below B I E k l).val.2| ≤ V + 1 := by
  have r := room R
  have n := both_near (fun z => do let i ← I z; return decide (k < i.2)) (fun z => do let i ← I z; let a ← E.rows z; return decide (i.1 < a.1 ∧ i.1 ≤ l ∧ k < a.1)) h.base.lo h.base.hi
  exact ⟨n.1.trans (by omega), n.2.trans (by omega)⟩

theorem above_near (k l : ℤ) : |(Dual.above B I E k l).val.1| ≤ V + 1 ∧ |(Dual.above B I E k l).val.2| ≤ V + 1 := by
  have r := room R
  have n := both_near (fun z => do let i ← I z; let a ← E.rows z; return decide (a.2 < i.2 ∧ a.2 ≤ l ∧ k < i.2)) (fun z => do let i ← I z; return decide (i.1 ≤ l)) h.base.lo h.base.hi
  exact ⟨n.1.trans (by omega), n.2.trans (by omega)⟩

/-- The empty interval in place of these. -/
theorem none_near : |(pure (B.lo + 1, B.lo) : Steps (ℤ × ℤ)).val.1| ≤ V + 1 ∧ |(pure (B.lo + 1, B.lo) : Steps (ℤ × ℤ)).val.2| ≤ V + 1 := by
  have r := room R; have a := h.base.lo
  simp only [val_pure]
  constructor <;> (rw [abs_le] at *; omega)

theorem none_fit : σ.fits (B.lo + 1) = true := fit_v R ((none_near R h).1.trans (by have := room R; omega))

include hE hI

theorem below_safe (k l : ℤ) : Dual.below.Safe σ B I E k l d0 d1 d2 d3 d4 d5 d6 d7 d8 dI e0 e1 e2 :=
  both_safe (room R).2.2.1 h.base.lo h.base.hi (fun i a => hI i (by omega)) fun i a => ⟨hI i (by omega), hE.rows i (by omega)⟩

theorem above_safe (k l : ℤ) : Dual.above.Safe σ B I E k l d0 d1 d2 d3 d4 d5 d6 d7 d8 dI e0 e1 e2 :=
  both_safe (room R).2.2.1 h.base.lo h.base.hi (fun i a => ⟨hI i (by omega), hE.rows i (by omega)⟩) fun i a => hI i (by omega)

end Beside

/-! ### Additions -/

/-- One more or one less on the union of two intervals. -/
theorem addTwo_safe (R : Space σ Y V) {C : Cold} {D0 : ℤ → Prop} {D1 : ℤ → ℤ → Prop} (hC : C.Small C₀) (hV : C₀ + O + 1 ≤ V) {v : Vec} (hv : v.Fits O (V - 1)) (hw : Within Y v) {r s : ℤ × ℤ} {c : ℤ}
    (hr : |r.1| ≤ V + 1 ∧ |r.2| ≤ V + 1) (hs : |s.1| ≤ V + 1 ∧ |s.2| ≤ V + 1) (hc : |c| ≤ 1) (hD : ∀ a b, |a| ≤ Y + 2 → |b| ≤ Y + 2 → D1 a b) : Dual.addTwo.Safe σ C v r s c D0 D1 := by
  have q := room R
  have v1 : v.Fits O V := hv.mono le_rfl (by omega)
  refine ⟨fun _ => add_safe q.1 hC (by omega) v1 hw _ ?_ hc hD, fun _ => add_safe q.1 hC (by omega) v1 hw _ (hr.2.trans (by omega)) hc hD, ?_⟩
  · have a := hr.2; have b := hs.2; rw [abs_le] at *; omega
  · rintro - _ rfl
    exact add_safe q.1 hC (O := O + 1) (by omega) ((Vec.add_one hC (by omega) hv _ _ hc).mono le_rfl (by omega)) hw _ (hs.2.trans (by omega)) hc hD

theorem addTwo_within {C : Cold} {v : Vec} (hw : Within Y v) (r s : ℤ × ℤ) (c : ℤ) : Within Y (Dual.addTwo C v r s c).val := by
  simp only [Dual.addTwo, val_ite, val_bind]
  split_ifs <;> exact hw

end RangeLIS.Machine.Below.Ask.Max
