import RangeLIS.Machine.BelowSafeDualEdit

/-!
# One maximum fits into words (4): one change

`edit_safe`: **one change of a maximum** (`Dual.edit`, `LiveDefs.lean`) is safe: every number that it makes fits into a word, and every reader is asked inside of its domain. The hypotheses: the room (`Space`), the state
(`Ok`), readers of the old and the new matrix that are at most `V` and may be asked in rows with `|z| ≤ Y + 2`, a change with small numbers (`EventSafe`).

It is not said that the result is right or fast, and nothing about the next state: its bounds are `Dual.edit_size` in `SizeLive.lean`. That the field `hullN` of `EventSafe` cannot be left out: `BelowSafeDualFalse.lean`. That all
of them hold together on a machine: `BelowSafeDualTest.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask.Max

open RangeLIS RangeLIS.BelowHalf Steps
open C.RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Store (Vec)

variable {σ : Setting} {Y V C₀ O : ℤ} {B : Dual.Base} {R' : Dual.Roots} {M M' : ℤ → ℤ → Steps ℤ} {E : Dual.Event} {d0 d1 d3 d5 d7 e0 e1 : ℤ → Prop} {d2 d4 d6 d8 dM dM' e2 : ℤ → ℤ → Prop}

/-- **One change.** -/
theorem edit_safe (R : Space σ Y V) (h : Ok Y V C₀ O B R' d0 d1 d2 d3 d4 d5 d6 d7 d8) (hM : ∀ z x, |z| ≤ Y + 2 → dM z x) (nM : ∀ z x, |(M z x).val| ≤ V) (hM' : ∀ z x, |z| ≤ Y + 2 → dM' z x)
    (nM' : ∀ z x, |(M' z x).val| ≤ V) (hE : EventSafe Y V E e0 e1 e2) : Dual.edit.Safe σ B M M' R' E d0 d1 d2 d3 d4 d5 d6 d7 d8 dM dM' e0 e1 e2 := by
  have hH : HullIn Y V E := hE.hullN
  have q := room R; have v0 := h.V0; have cV := h.room
  have hc : |(if E.up = true then 1 else -1 : ℤ)| ≤ 1 := by split_ifs <;> simp
  have hc' : |(-(if E.up = true then 1 else -1) : ℤ)| ≤ 1 := by rwa [abs_neg]
  have hJ := changed_near (M := M) R h hE
  generalize hc0 : (if E.up = true then 1 else -1 : ℤ) = c at hc hc'
  have sG : (R'.G.add B.G (Dual.changed B M R' E).val.1 (Dual.changed B M R' E).val.2 c).val.Fits (O + 1) V := (Vec.add_one h.small.G le_rfl h.fits.G _ _ hc).mono le_rfl (by omega)
  have wG : Within Y (R'.G.add B.G (Dual.changed B M R' E).val.1 (Dual.changed B M R' E).val.2 c).val := within h.ends.2.1
  have gS := fun x => get_safe (D1 := d4) q.1 h.small.G (by omega) sG wG x (h.cold.G x)
  have gN := fun x => Vec.get_size h.small.G (by omega : C₀ + (O + 1) ≤ V) sG x
  have uS : ∀ z, |z| ≤ Y + 2 → Store.Vec.get.Safe σ B.u R'.u z d5 d6 := fun z hz => u_safe R h hz
  have uN : ∀ z, |(R'.u.get B.u z).val| ≤ V - 2 := fun z => (h.uN z).trans (by omega)
  have old : ∀ z, |z| ≤ Y + 2 → Dual.ends.Safe σ B M R' z d0 d1 d2 d3 d4 d5 d6 d7 d8 dM := fun z hz => ends_safe R h hM nM hz
  have new := fun z (hz : |z| ≤ Y + 2) => fresh_safe (d1 := d1) (d2 := d2) (d3 := d3) (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) (d8 := d8) R nM' gS gN hM' h.small (by omega) h.cold.adm uS uN hE hJ hz
  have move := fun z (hz : |z| ≤ Y + 2) => moved_safe (d1 := d1) (d2 := d2) (d3 := d3) (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) (d8 := d8) R nM' gS gN hM' h.small (by omega) h.cold.adm uS uN hE hJ hz
  have moveN := fun z => moved_near (M := M') (E := E) (g := (R'.G.add B.G (Dual.changed B M R' E).val.1 (Dual.changed B M R' E).val.2 c).val.get B.G) (J := (Dual.changed B M R' E).val) h.small (by omega) uN z
  have z0 : R'.z.Fits O (V - 1) := h.fits.z.mono le_rfl (by omega)
  have w0 : Within Y R'.z := within h.ends.2.2.2
  have z1 : ∀ r s, (Dual.addTwo B.z R'.z r s (-c)).val.Fits (O + 2) (V - 1) := fun r s => (Dual.addTwo_size h.small.z le_rfl h.fits.z r s hc').mono le_rfl (by omega)
  have z2 : ∀ r s r' s', (Dual.addTwo B.z (Dual.addTwo B.z R'.z r s (-c)).val r' s' c).val.Fits (O + 2 + 2) V := fun r s r' s' =>
    (Dual.addTwo_size h.small.z (V := C₀ + O + 2) (by omega) (Dual.addTwo_size h.small.z le_rfl h.fits.z r s hc') r' s' hc).mono le_rfl (by omega)
  have meet := fun I k l => meets_near R h hH I k l
  have first : ∀ I I' k l k' l', Dual.addTwo.Safe σ B.z R'.z (Dual.meets B I E k l).val (Dual.meets B I' E k' l').val (-c) d7 d8 := fun I I' k l k' l' =>
    addTwo_safe R h.small.z (by omega) z0 w0 (meet I k l) (meet I' k' l') hc' h.cold.z'
  have second : ∀ r s (r' s' : ℤ × ℤ), |r'.1| ≤ V + 1 ∧ |r'.2| ≤ V + 1 → |s'.1| ≤ V + 1 ∧ |s'.2| ≤ V + 1 → Dual.addTwo.Safe σ B.z (Dual.addTwo B.z R'.z r s (-c)).val r' s' c d7 d8 := fun r s r' s' a b =>
    addTwo_safe R h.small.z (by omega) (z1 r s) (addTwo_within w0 _ _ _) a b hc h.cold.z'
  have weight : ∀ w : ℤ × ℤ, E.wt = some w → Store.Vec.add.Safe σ B.b R'.b w.1 w.2 c d1 d2 := fun w e =>
    add_safe q.1 h.small.b (by omega) h.fitsV.b (within h.ends.1) _ ((hE.wt w e).2.trans (by omega)) hc fun a b _ _ => h.cold.b' a b
  have third : ∀ r s r' s' (w : ℤ × ℤ), E.wt = some w → Store.Vec.add.Safe σ B.z (Dual.addTwo B.z (Dual.addTwo B.z R'.z r s (-c)).val r' s' c).val w.1 w.2 (-c) d7 d8 := fun r s r' s' w e =>
    add_safe q.1 h.small.z (by omega) (z2 r s r' s') (addTwo_within (addTwo_within w0 _ _ _) _ _ _) _ ((hE.wt w e).2.trans (by omega)) hc' h.cold.z'
  have put := place_safe R h (e := Dual.candidate E (Dual.changed B M R' E).val) move (fun z => (moveN z).trans (by omega)) (fun k z hz (_ : True) => candidate_safe R hE hJ k hz) [0, 1, 2, 3, 4, 5, 6, 7]
  have bel := fun I k l => below_near (E := E) (I := I) R h k l
  have abo := fun I k l => above_near (E := E) (I := I) R h k l
  have non := none_near R h
  unfold Dual.edit.Safe
  rw [hc0]
  refine ⟨changed_safe R h hM nM hE hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl
    exact add_safe q.1 h.small.G (by omega) h.fitsV.G (within h.ends.2.1) _ (hJ.2.trans (by omega)) hc fun a b _ _ => h.cold.G' a b
  · rintro _ rfl; exact fit_v R (by have := hJ.1; rw [abs_le] at *; omega)
  · rintro _ rfl _ rfl _ rfl; exact meets_safe R h hE (fun z hz => ⟨fun _ => old z hz, fun _ => new z hz⟩) _ _
  · rintro _ rfl; exact fit_v R (by have := hJ.2; rw [abs_le] at *; omega)
  · rintro _ rfl _ rfl _ rfl; exact meets_safe R h hE (fun z hz => ⟨fun _ => old z hz, fun _ => new z hz⟩) _ _
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl; exact first _ _ _ _ _ _
  · rintro _ rfl _ rfl _ rfl _; exact below_safe R h hE (fun z hz => ⟨fun _ => new z hz, fun _ => old z hz⟩) _ _
  · rintro _ rfl _ rfl _ rfl _ _; exact above_safe R h hE (fun z hz => ⟨fun _ => new z hz, fun _ => old z hz⟩) _ _
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl; exact second _ _ _ _ (bel _ _ _) (abo _ _ _)
  · rintro _ rfl _ rfl _ rfl - -; exact put
  · rintro _ rfl _ rfl - - w e; exact weight w e
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl _ rfl w e; exact third _ _ _ _ w e
  · rintro _ rfl - -; exact none_fit R h
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl; exact second _ _ _ _ (bel _ _ _) non
  · rintro _ rfl _ rfl _ rfl - -; exact put
  · rintro _ rfl _ rfl - - w e; exact weight w e
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl _ rfl w e; exact third _ _ _ _ w e
  · rintro _ rfl -; exact none_fit R h
  · rintro _ rfl _ rfl _ rfl _ _; exact above_safe R h hE (fun z hz => ⟨fun _ => new z hz, fun _ => old z hz⟩) _ _
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl; exact second _ _ _ _ non (abo _ _ _)
  · rintro _ rfl _ rfl _ rfl - -; exact put
  · rintro _ rfl _ rfl - - w e; exact weight w e
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl _ rfl w e; exact third _ _ _ _ w e
  · rintro _ rfl - -; exact none_fit R h
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl; exact second _ _ _ _ non non
  · rintro _ rfl _ rfl _ rfl - -; exact put
  · rintro _ rfl _ rfl - - w e; exact weight w e
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl - _ rfl - _ rfl _ rfl w e; exact third _ _ _ _ w e

end RangeLIS.Machine.Below.Ask.Max
