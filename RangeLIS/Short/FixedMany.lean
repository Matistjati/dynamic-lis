import RangeLIS.Short.FixedState
import RangeLIS.Short.FixedView
import RangeLIS.Short.FixedCold

/-!
# lem:fixed, part 16: many points, the parts and the desk are right

**Paper:** `lem:fixed`, "Many points": "Its helper is the structure of this lemma for the transfer of the group.  If the group contains sources, the helper for their starting legs is the structure of this lemma for the group and these sources."

**`many_parts`**: `Parts.Good`.  **`many_desk`**: `Desk.Good` at the date of the birth.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)
open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {leg : Bool} {W : Truth} {E : Env} {h : ℕ} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {k ω K : ℕ} {T G : SMaker}

/-- On a shape without entries everything is near. -/
theorem near_void {S : Shape} {A B : Mat} (e : ∀ i z, ¬ S.Feas i z) : Low.Near S k A B :=
  Low.Near.more ⟨A, .refl fun _ t j _ _ _ f _ _ => (e t j f).elim, fun i z f => (e i z f).elim⟩ (Nat.zero_le k)

/-- The sources of the group `f`. -/
noncomputable def srcAt (leg : Bool) (W : Truth) (r : Life) (C : CalcData) : ℕ → List PaperText.Below.Pt
  | 0 => []
  | f + 1 => (partG W r C leg f).src

/-- The state as a term. -/
noncomputable def manySt (T G : SMaker) (leg : Bool) (W : Truth) (r : Life) (C : CalcData) (k : ℕ) : MSt T G := ⟨C, ((List.range C.t).map (grpAt T G leg W r C k)).toArray⟩

section
variable (H : Setup leg W E h r C Zs) (hk : k ≤ r.cs.length) (nf : ¬ r.fin k)
include H hk nf

/-- The helper of a part, as the calculation sees it. -/
theorem part_side {l : Bool} {A : SMaker} (hA : FC E ω K l A (Lv h l)) (h1 : 1 ≤ ω) (hK : 1 ≤ K) (hl : l = true → leg = true) {f : ℕ} (hf : f < C.t) : let e := ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length
    (chairAt A W r (partG W r C l f) k).side.Good (shapeOf l (partG W r C l f)) (matOf l W (partG W r C l f) r.G.I.D₀) (matOf l W (partG W r C l f) (r.date k)) e ω K (K * r.G.N.g * e) (K * K * r.G.N.g ^ 2 * e) False := by
  classical
  have g := chair_good hA (fun u u' e => by unfold matOf cutOf ptsOf; rw [e]) h1 hK (grp_sits H hl hf) hk
  dsimp only at g
  rw [once_saved H.lv.1] at g
  have e : (partLife W r (partG W r C l f) k).G.N.g = r.G.N.g := by show (partG W r C l f).N.g = _; rw [partG_eq]
  have o : (partG W r C l f).I = C.slab r.G.I (f + 1) := by rw [partG_eq]
  have nf' : r.fin k = False := propext ⟨nf, False.elim⟩
  simp only [nf', if_false, e, o] at g
  exact g

/-- **The view of each group.** -/
theorem group_ok (hT : FC E ω K false T (Lv h false)) (hG : FC E ω K true G (Lv h true)) (h1 : 2 ≤ ω) (hK : 1 ≤ K) {f : ℕ} (hf : f < C.t) :
    ((grpAt T G leg W r C k f).view r.G.I).Good W (C.slab r.G.I (f + 1)) r.G.I.D₀ (r.date k) ω K (K * r.G.N.g) (K * K * r.G.N.g ^ 2) False (Pairs r.G.I) (srcAt leg W r C (f + 1)) (C.fst (f + 1)) := by
  have F := grp_fits H (l := false) (fun h => by cases h) hf
  have ck : (chairAt T W r (partG W r C false f) k).k = ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length := by
    rw [chairAt_k, (child_dates H.ok.right F k hk).1, once_saved H.lv.1, partG_eq]
  have m : (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length ≤ 2 * W.n := by
    have p := F.place
    have q := pts_le (G := partG W r C false f) H.ok.truth p r.G.I.D₀
    rw [partG_eq] at q
    change (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length ≤ _ at q
    omega
  have legs : (grpAt T G leg W r C k f).legs.Good (legShape (C.slab r.G.I (f + 1)) (srcAt leg W r C (f + 1)) (C.fst (f + 1))) (legsAt W (C.slab r.G.I (f + 1)) (srcAt leg W r C (f + 1)) (C.fst (f + 1)) r.G.I.D₀)
      (legsAt W (C.slab r.G.I (f + 1)) (srcAt leg W r C (f + 1)) (C.fst (f + 1)) (r.date k)) ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length ω K (K * r.G.N.g * ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length)
      (K * K * r.G.N.g ^ 2 * ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length) False := by
    cases leg with
    | true => exact part_side H hk nf hG (by omega) hK (fun h => h) hf
    | false =>
      have s0 : srcAt false W r C (f + 1) = [] := by show (partG W r C false f).src = []; rw [partG_eq]; rfl
      have v : ∀ i z, ¬ (legShape (C.slab r.G.I (f + 1)) (srcAt false W r C (f + 1)) (C.fst (f + 1))).Feas i z := fun i z q => by
        have := (feas_full.1 q).1; rw [s0] at this; simp only [List.length_nil, Nat.cast_zero] at this; omega
      exact idle_good v (near_void v) hK
  have t := part_side H hk nf hT (by omega) hK (fun h => by cases h) hf
  have x := one_view (I := C.slab r.G.I (f + 1)) (m := (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length) H.right.place.labels.2.1 h1 m t legs
  unfold Grp.view
  rw [show (grpAt T G leg W r C k f).t.k = _ from ck]
  exact x

/-- **Right parts.** -/
theorem many_parts (hT : FC E ω K false T (Lv h false)) (hG : FC E ω K true G (Lv h true)) (h1 : 2 ≤ ω) (hK : 1 ≤ K) :
    ((manySt T G leg W r C k).parts leg (baseOf leg W r.G)).Good (calcFor leg W r.G C) W r.G.I.D₀ (r.date k) ω K (K * r.G.N.g) (K * K * r.G.N.g ^ 2) False (srcAt leg W r C) := by
  have R := H.ok.right
  have dt := R.dates k
  have now := dt.1.2.trans R.span.2
  have F := calc_facts H.ok.truth H.right H.cut
  have grp : ∀ f < C.t, ((manySt T G leg W r C k).parts leg (baseOf leg W r.G)).group (f + 1) = (grpAt T G leg W r C k f).view r.G.I := fun f hf => many_view (T := T) (G := G) r.G.I hf
  refine ⟨fun f f1 f2 => ?_, fun f hf => ?_⟩ <;> [skip; replace hf : f ≤ C.t := hf] <;> [replace f2 : f ≤ C.t := f2; skip]
  · obtain ⟨f, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
    rw [grp f f2]
    exact group_ok H hk nf hT hG h1 hK f2
  · intro e
    cases f with
    | zero =>
      cases leg with
      | true =>
        have v : ∀ i z, ¬ (C.newShape r.G.I 0).Feas i z := fun i z q => by have := F.zero i z q; cases this
        exact idle_good v (near_void v) hK
      | false =>
        have cut : ∀ D, (calcFor false W r.G C).F D 0 = transfer (ptsOf W r.G.I D) r.G.I.a r.G.I.a (Om W.n) := fun D => by rw [F.prof D 0 (Nat.zero_le _), H.cut.cuts.2.1.1]; rfl
        have val : ∀ D x z, (calcFor false W r.G C).F D 0 x z = if x ≤ z then 0 else -Om r.G.sd.n * (x - z) := fun D x z => by
          have s0 : WaveLIS.score (ptsOf W r.G.I D) (r.G.I.a, x) (r.G.I.a, z) = 0 := by
            have : (ptsOf W r.G.I D).filter (WaveLIS.interior (r.G.I.a, x) (r.G.I.a, z)) = [] := List.filter_eq_nil_iff.2 fun r _ => by simp only [WaveLIS.interior, decide_eq_true_eq]; omega
            unfold WaveLIS.score; rw [this]; rfl
          rw [cut D, show r.G.sd.n = W.n by rw [H.right.seed]; rfl]
          unfold transfer; rw [s0]
        have near : Low.Near (C.newShape r.G.I 0) (3 * e) ((calcFor false W r.G C).F r.G.I.D₀ 0) ((calcFor false W r.G C).F (r.date k) 0) := by
          refine Low.Near.more ⟨_, .refl ?_, fun i z _ => by rw [val, val]⟩ (Nat.zero_le _)
          exact (F.ok r.G.I.D₀ le_rfl H.right.place.birth).rise _ le_rfl le_rfl 0 (Nat.zero_le _)
        exact void_good (fun x z _ => val _ x z) (fun x z _ => by rw [val, val]) near hK
    | succ f =>
      cases leg with
      | false =>
        have v : ∀ i z, ¬ (C.newShape r.G.I (f + 1)).Feas i z := fun i z q => by have := (F.enter r.G.I.D₀ le_rfl H.right.place.birth f hf i z q).1; cases this
        exact idle_good v (near_void v) hK
      | true =>
        replace hf : f < C.t := hf
        have g := part_side H hk nf hG (by omega) hK (fun h => h) hf
        have so := (cut_names H.right H.cut)
        have rf := so.2.2.2.1 f (by omega); have rf' := so.2.2.2.1 (f + 1) hf
        have pos := List.length_pos_iff.2 (H.right.some rfl)
        have down : C.fst (f + 1) ≤ C.fst f := (F.ok r.G.I.D₀ le_rfl H.right.place.birth).suffix.1 f hf
        have src : (partG W r C true f).src = (r.G.src.drop (C.fst (f + 1) - r.G.i₀).toNat).take (C.fst f - C.fst (f + 1)).toNat := by rw [partG_eq]; rfl
        have len : ((partG W r C true f).src.length : ℤ) = C.fst f - C.fst (f + 1) := by rw [src, List.length_take, List.length_drop]; have := so.1; omega
        have sh : shapeOf true (partG W r C true f) = C.newShape r.G.I (f + 1) := by
          change full (partG W r C true f).i₀ ((partG W r C true f).i₀ + (partG W r C true f).src.length - 1) _ _ = full _ _ _ _
          rw [len, partG_eq]; dsimp only [CalcData.slab]; congr 1; ring
        have vals : ∀ D, r.G.I.D₀ ≤ D → D ≤ W.es.length → ∀ i z, (C.newShape r.G.I (f + 1)).Feas i z → (calcFor true W r.G C).F D (f + 1) i z = matOf true W (partG W r C true f) D i z := fun D d1 d2 i z q => by
          rw [(F.enter D d1 d2 f hf i z q).2]
          have q' := (feas_full.1 q).1
          have s : source' (partG W r C true f).src (C.fst (f + 1)) i = source' r.G.src r.G.i₀ i := by
            unfold source'
            rw [src, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), List.getElem?_drop, List.getD_eq_getElem?_getD]
            congr 2; omega
          have o : (partG W r C true f).I = C.slab r.G.I (f + 1) ∧ (partG W r C true f).i₀ = C.fst (f + 1) := by rw [partG_eq]; exact ⟨rfl, rfl⟩
          rw [matOf_leg, o.1, o.2]
          unfold legsAt legSecond
          rw [s]; rfl
        rw [sh] at g
        have g' := Side.Good.congr' g (vals _ le_rfl H.right.place.birth) (vals _ dt.1.1 now)
        have en : ((manySt T G true W r C k).parts true (baseOf true W r.G)).enter (f + 1) = (chairAt G W r (partG W r C true f) k).side := by
          change ((manySt T G true W r C k).view r.G.I (f + 1)).legs = _
          rw [show (manySt T G true W r C k).view r.G.I (f + 1) = _ from many_view (T := T) (G := G) r.G.I hf]; rfl
        rw [en]
        exact ⟨g'.old, g'.path.more (by show _ ≤ 3 * ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length; omega), g'.diff, g'.new, g'.flat⟩
end

end RangeLIS.Short.Fixed
