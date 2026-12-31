import RangeLIS.Machine.BelowSafeDualStore

/-!
# One maximum fits into words (2): rows, winners, changed maxima

`Ok Y V C₀ O B R …`: the state of a maximum after some changes (`Y` bounds the axes, `V` the values). `HullIn Y V E`: what `hull` of the change `E` returns is at most `V + 1`,
the field `hullN` of `EventSafe`; without it a change is not always safe (`BelowSafeDualFalse.lean`).

* `gap_safe`, `span_safe`, `ends_safe`, `tied_safe`, `ask_safe`: the reading of the state.
* `meets_safe`, `hit_safe`, `spot_safe`, `changed_safe`: the changed maxima; `changed_near`: their ends are at most `V + 1`.

The readers `M z x` of the matrix are asked at every argument `x` (also far outside), but only in rows with `|z| ≤ Y + 2`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask.Max

open RangeLIS RangeLIS.BelowHalf Steps
open BlocksSafe (Far Top far_top far_pos fit fit_abs)
open C.RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Store (Cold Node Vec)

variable {σ : Setting} {Y V C₀ O : ℤ} {B : Dual.Base} {R' : Dual.Roots} {M M' : ℤ → ℤ → Steps ℤ} {E : Dual.Event} {d0 d1 d3 d5 d7 e0 e1 : ℤ → Prop} {d2 d4 d6 d8 dM dM' e2 : ℤ → ℤ → Prop}

/-- The state of a maximum after some changes. -/
structure Ok (Y V C₀ O : ℤ) (B : Dual.Base) (R : Dual.Roots) (d0 d1 : ℤ → Prop) (d2 : ℤ → ℤ → Prop) (d3 : ℤ → Prop) (d4 : ℤ → ℤ → Prop) (d5 : ℤ → Prop) (d6 : ℤ → ℤ → Prop) (d7 : ℤ → Prop)
    (d8 : ℤ → ℤ → Prop) : Prop where
  small : B.Small C₀
  base : BaseIn Y B
  fits : R.Fits O (C₀ + O)
  ends : R.In Y
  room : C₀ + O + 10 ≤ V
  cold : ColdSafe Y d0 d1 d2 d3 d4 d5 d6 d7 d8

/-- The interval that `hull` returns. -/
def HullIn (Y V : ℤ) (E : Dual.Event) : Prop := ∀ l h, |l| ≤ Y + 2 → |h| ≤ Y + 2 → |(E.hull l h).val.1| ≤ V + 1 ∧ |(E.hull l h).val.2| ≤ V + 1

theorem room (R : Space σ Y V) : 4 * (Y + V) + 20 ≤ Far σ ∧ 2 * (V + 4) + 1 ≤ Top σ ∧ 2 * Y + 1 ≤ Top σ ∧ 1 ≤ Y ∧ 2 * Y + 10 ≤ V := by
  have := R.val; have := R.le; have := R.one; have := far_le (σ := σ)
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem fit_v (R : Space σ Y V) {x : ℤ} (h : |x| ≤ 2 * V + 4) : σ.fits x = true := fit_abs (by have := room R; omega)

theorem within {v : Vec} (h : v.In Y) : Within Y v := ⟨h.1, h.2.1⟩

/-! ### Any reader `g` of the maxima -/

section Reader

variable {g : ℤ → Steps ℤ} {dg : ℤ → Prop} (R : Space σ Y V) (nM : ∀ z x, |(M z x).val| ≤ V) (hg : ∀ x, dg x) (ng : ∀ x, |(g x).val| ≤ V)
include R nM hg ng

theorem gap_safe {z x : ℤ} (hM : dM z x) : Dual.gapAt.Safe σ M g z x dM dg := by
  refine ⟨hg x, hM, ?_⟩
  rintro _ rfl _ rfl
  have a := ng x; have b := nM z x
  exact fit_v R (by rw [abs_le] at *; omega)

/-- **All minimizers of a row**, from one of them. -/
theorem span_safe (hM : ∀ z x, |z| ≤ Y + 2 → dM z x) (hB : B.Small C₀) (hV : C₀ ≤ V) (h0 : ∀ z, |z| ≤ Y + 2 → d0 z) {z w : ℤ} (hz : |z| ≤ Y + 2) (hw : |w| ≤ V) :
    Dual.span.Safe σ B M g z w d0 d1 d2 d3 d4 d5 d6 d7 d8 dM dg := by
  have r := room R
  have ha := hB.adm z; have hx := hB.x1
  have gap : ∀ x, Dual.gapAt.Safe σ M g z x dM dg := fun x => gap_safe R nM hg ng (hM z x hz)
  refine ⟨h0 z hz, gap w, ?_, ?_⟩
  · rintro _ rfl _ rfl
    exact around_safe (H := V) (by omega) (by omega) (by omega) hw gap
  · rintro _ rfl _ rfl _ rfl
    have := (around_near (H := V) (lo := (B.adm z).val) (fun x => do let v ← Dual.gapAt M g z x; return decide (v = (Dual.gapAt M g z w).val)) (by omega) (hx.trans hV) hw).2
    exact fit_v R (by rw [abs_le] at *; omega)

end Reader

/-! ### The state -/

section State

variable (R : Space σ Y V) (h : Ok Y V C₀ O B R' d0 d1 d2 d3 d4 d5 d6 d7 d8)
include h

theorem Ok.V0 : 0 ≤ C₀ ∧ 0 ≤ O := ⟨h.small.pos, h.fits.b.pos⟩

/-- All values of the state are at most `V`. -/
theorem Ok.fitsV : R'.Fits O V := h.fits.mono le_rfl (by have := h.room; omega)

theorem Ok.uN (z : ℤ) : |(R'.u.get B.u z).val| ≤ C₀ + O := Vec.get_size h.small.u le_rfl h.fits.u z

theorem Ok.GN (x : ℤ) : |(R'.G.get B.G x).val| ≤ C₀ + O := Vec.get_size h.small.G le_rfl h.fits.G x

/-- The minimizers of a row: near the numbers of the state. -/
theorem ends_near (z : ℤ) : |(Dual.ends B M R' z).val.1| ≤ V - 9 ∧ |(Dual.ends B M R' z).val.2 - 1| ≤ V - 9 := by
  have := h.room; have := h.V0
  have a := Dual.span_size (M := M) (V := C₀ + O) h.small (by omega) (R'.G.get B.G) z (h.uN z)
  simp only [Dual.ends, val_bind]
  exact ⟨a.1.trans (by omega), a.2.trans (by omega)⟩

include R

theorem u_safe {z : ℤ} (hz : |z| ≤ Y + 2) : Store.Vec.get.Safe σ B.u R'.u z d5 d6 :=
  get_safe (room R).1 h.small.u (by have := h.room; omega) h.fitsV.u (within h.ends.2.2.1) z (h.cold.u z hz)

theorem G_safe (x : ℤ) : Store.Vec.get.Safe σ B.G R'.G x d3 d4 := get_safe (room R).1 h.small.G (by have := h.room; omega) h.fitsV.G (within h.ends.2.1) x (h.cold.G x)

/-- The first gap that is zero. -/
theorem zero_safe {l k : ℤ} (h1 : -(Y + V + 2) ≤ l) (h2 : |k| ≤ Y + V + 2) (hn : l ≤ k → |l| ≤ Y + 2 ∧ |k| ≤ Y + 2) (c : ℤ) : Store.Vec.firstLe.Safe σ B.z R'.z l k c d7 d8 :=
  firstLe_safe (room R).1 h.small.z (by have := h.room; omega) h.fitsV.z (within h.ends.2.2.2) h1 h2 hn h.cold.z' c

variable (hM : ∀ z x, |z| ≤ Y + 2 → dM z x) (nM : ∀ z x, |(M z x).val| ≤ V)
include hM nM

theorem ends_safe {z : ℤ} (hz : |z| ≤ Y + 2) : Dual.ends.Safe σ B M R' z d0 d1 d2 d3 d4 d5 d6 d7 d8 dM := by
  have := h.room; have := h.V0
  refine ⟨u_safe R h hz, ?_⟩
  rintro _ rfl
  exact span_safe R nM (G_safe R h) (fun x => (h.GN x).trans (by omega)) hM h.small (by omega) h.cold.adm hz ((h.uN z).trans (by omega))

omit hM nM in
/-- The rows with `x` among the minimizers, for any intervals `I`. -/
theorem tied_safe {I : ℤ → Steps (ℤ × ℤ)} {dI : ℤ → Prop} (hI : ∀ z, |z| ≤ Y + 2 → dI z) (x : ℤ) : Dual.tied.Safe σ B I x d0 d1 d2 d3 d4 d5 d6 d7 d8 dI :=
  both_safe (room R).2.2.1 h.base.lo h.base.hi (fun i a => hI i (by omega)) fun i a => hI i (by omega)

/-- **The maximum at `x`.** -/
theorem ask_safe (x : ℤ) : Dual.ask.Safe σ B M R' x d0 d1 d2 d3 d4 d5 d6 d7 d8 dM := by
  have r := room R
  refine ⟨G_safe R h x, tied_safe R h (fun z hz => ends_safe R h hM nM hz) x, ?_, ?_⟩ <;> rintro _ rfl
  all_goals
    obtain ⟨a, b⟩ : |(Dual.tied B (Dual.ends B M R') x).val.1| ≤ Y + 1 ∧ |(Dual.tied B (Dual.ends B M R') x).val.2| ≤ Y + 1 := both_near _ _ h.base.lo h.base.hi
    have a' := neg_le_of_abs_le a
  · exact zero_safe R h (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) 0
  · exact lastLe_safe r.1 h.small.z (by have := h.room; omega) h.fitsV.z (within h.ends.2.2.2) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩) h.cold.z' 0

/-! ### The changed maxima -/

variable (hE : EventSafe Y V E e0 e1 e2)
include hE

omit hM nM in
/-- **The rows with a minimizer on the changed arguments**, for any intervals `I`. -/
theorem meets_safe {I : ℤ → Steps (ℤ × ℤ)} {dI : ℤ → Prop} (hI : ∀ z, |z| ≤ Y + 2 → dI z) (k l : ℤ) : Dual.meets.Safe σ B I E k l d0 d1 d2 d3 d4 d5 d6 d7 d8 dI e0 e1 e2 := by
  refine ⟨both_safe (room R).2.2.1 h.base.lo h.base.hi (fun i a => ⟨hI i (by omega), hE.rows i (by omega)⟩) fun i a => ⟨hI i (by omega), hE.rows i (by omega)⟩, ?_, ?_⟩
  · rintro _ rfl _
    have n := both_near (fun z => do let i ← I z; let a ← E.rows z; return decide (a.1 < i.2 ∧ a.1 ≤ l ∧ k < i.2)) (fun z => do let i ← I z; let a ← E.rows z; return decide (i.1 < a.2 ∧ i.1 ≤ l ∧ k < a.2)) h.base.lo h.base.hi
    exact hE.hull _ _ (n.1.trans (by omega)) (n.2.trans (by omega))
  · intro _
    have := h.base.lo; have := room R
    exact fit_v R (by rw [abs_le] at *; omega)

omit hM nM hE in
theorem meets_near (hH : HullIn Y V E) (I : ℤ → Steps (ℤ × ℤ)) (k l : ℤ) : |(Dual.meets B I E k l).val.1| ≤ V + 1 ∧ |(Dual.meets B I E k l).val.2| ≤ V + 1 := by
  have n := both_near (fun z => do let i ← I z; let a ← E.rows z; return decide (a.1 < i.2 ∧ a.1 ≤ l ∧ k < i.2)) (fun z => do let i ← I z; let a ← E.rows z; return decide (i.1 < a.2 ∧ i.1 ≤ l ∧ k < a.2)) h.base.lo h.base.hi
  have := h.base.lo; have := room R
  simp only [Dual.meets, val_bind, val_ite, val_pure]
  split_ifs
  · exact hH _ _ (n.1.trans (by omega)) (n.2.trans (by omega))
  · constructor <;> (rw [abs_le] at *; dsimp only; omega)

theorem hit_safe (x : ℤ) : Dual.hit.Safe σ B M R' E x d0 d1 d2 d3 d4 d5 d6 d7 d8 dM e0 e1 e2 := by
  have r := room R
  have c := hE.colsN x
  refine ⟨tied_safe R h (fun z hz => ends_safe R h hM nM hz) x, hE.cols x, ?_, ?_⟩
  · rintro _ rfl; exact fit_v R (by rw [abs_le] at *; omega)
  · rintro _ rfl _ rfl
    obtain ⟨a, b⟩ : |(Dual.tied B (Dual.ends B M R') x).val.1| ≤ Y + 1 ∧ |(Dual.tied B (Dual.ends B M R') x).val.2| ≤ Y + 1 := both_near _ _ h.base.lo h.base.hi
    rw [abs_le] at a b c
    exact zero_safe R h (by omega) (by rw [abs_le]; omega) (fun _ => by constructor <;> (rw [abs_le]; omega)) 0

variable (hH : HullIn Y V E)
include hH

theorem spot_safe : Dual.spot.Safe σ B M R' E d0 d1 d2 d3 d4 d5 d6 d7 d8 dM e0 e1 e2 := by
  have r := room R
  have a := abs_le.1 h.base.lo; have b := abs_le.1 h.base.hi
  have inside : ∀ {l k c z : ℤ}, some z = (R'.z.firstLe B.z (max B.lo l) (min B.hi k) c).val → |z| ≤ Y + 2 := fun e => by have := firstLe_mem e; rw [abs_le]; omega
  refine ⟨fun _ => meets_safe R h hE (fun z hz => ends_safe R h hM nM hz) _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ rfl
    have m := abs_le.1 (meets_near R h hH (Dual.ends B M R') B.x0 B.x1).2
    exact zero_safe R h (by omega) (by rw [abs_le]; omega) (fun _ => by constructor <;> (rw [abs_le]; omega)) 0
  · rintro _ _ rfl _ rfl z e; exact ends_safe R h hM nM (inside e.symm)
  · rintro _ _ rfl _ rfl z e; exact hE.rows z (inside e.symm)
  · rintro w e
    have m := abs_le.1 (hE.wt w e).2
    exact zero_safe R h (by omega) (by rw [abs_le]; omega) (fun _ => by constructor <;> (rw [abs_le]; omega)) 0
  · rintro w _ _ rfl z e; exact u_safe R h (inside e.symm)

omit R hM nM hH in
theorem spot_near {m : ℤ} (e : some m = (Dual.spot B M R' E).val) : |m| ≤ V := by
  have v := h.V0; have := h.room
  unfold Dual.spot at e
  split at e
  · simp only [val_bind] at e
    split at e
    · simp at e
    · simp only [val_bind, val_pure, Option.some.injEq] at e
      rw [e]; exact (h.uN _).trans (by omega)
  · simp only [val_bind] at e
    split at e
    · simp at e
    · rename_i z _
      simp only [val_bind, val_pure, Option.some.injEq] at e
      have a := (ends_near (M := M) h z).1; have b := (hE.rowsN z).1
      rw [e, abs_le] at *; omega

/-- **The interval of the changed maxima**, from the old version. -/
theorem changed_safe : Dual.changed.Safe σ B M R' E d0 d1 d2 d3 d4 d5 d6 d7 d8 dM e0 e1 e2 := by
  have r := room R
  have a := h.base.x0; have b := h.base.x1
  refine ⟨fun _ => spot_safe R h hM nM hE hH, fun _ => fit_v R (by rw [abs_le] at *; omega), ?_, ?_⟩
  · rintro _ _ rfl m e
    exact around_safe (H := V) (by omega) (by rw [abs_le] at *; omega) (by omega) (spot_near h hE e.symm) fun x => hit_safe R h hM nM hE x
  · intro _
    exact both_safe (H := Y) r.2.2.1 a b (fun x _ => ⟨ask_safe R h hM nM x, hE.cols x⟩) fun x _ => ⟨ask_safe R h hM nM x, hE.cols x⟩

omit hM nM hH in
theorem changed_near : |(Dual.changed B M R' E).val.1| ≤ V + 1 ∧ |(Dual.changed B M R' E).val.2| ≤ V + 1 := by
  have r := room R
  have a := h.base.x0; have b := h.base.x1
  simp only [Dual.changed, val_ite, val_bind]
  split_ifs
  · generalize hm : (Dual.spot B M R' E).val = o
    cases o with
    | none => simp only [val_pure]; constructor <;> (rw [abs_le] at *; omega)
    | some m => exact around_near _ (by rw [abs_le] at *; omega) (by omega) (spot_near h hE hm.symm)
  · have := both_near (H := Y) (fun j => do let w ← (do let r ← Dual.ask B M R' j; return r.2 : Steps (ℤ × ℤ)); let e ← E.cols j; return decide (e.1 ≤ w.1))
      (fun j => do let w ← (do let r ← Dual.ask B M R' j; return r.2 : Steps (ℤ × ℤ)); let e ← E.cols j; return decide (w.2 < e.2)) a b
    exact ⟨this.1.trans (by omega), this.2.trans (by omega)⟩

end State

end RangeLIS.Machine.Below.Ask.Max
