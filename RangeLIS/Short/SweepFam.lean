import RangeLIS.Short.SweepGroup
import RangeLIS.Short.ClaimsCalc

/-!
# Short proof: the profiles of a low calculation at one date

**Paper:** `sec:low-calculation`, `lem:family`, `lem:artificial`.

| words of the text | here |
|---|---|
| "a row `x > z` in (eq:pass) is worse than the row `z`, since `Ω > 1`; so the products are those of lem:family" | `sweep_fam`: the profiles `lowCalc` of the contract are the families `Low.fam` of the library, where only the rows `x ≤ z` are used |
| "Each input falls by `1` on a prefix at a drop, and there are `≤ V'` drops" (lem:family (b)) | `low_shaped`, `low_drops`, from `fam_names`, `fam_drops` |
| "`F^{f+1}_i(z)` is the maximum over the sites `x ≤ z`" | `low_next`, with the extended transfer of the group |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Shaped fam divider)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open RangeLIS.PaperText.Below (tr OkRun)
open RangeLIS.BelowHalf.Meet (Mat)

variable {b : ℕ} {W : Truth} {I : Place} {u : ℕ} {C : CalcData} {μ : ℤ}

/-- A score of the place is a transfer of the file. -/
theorem sweep_trans (hW : W.Ok b) {x z : ℤ} (h1 : I.d ≤ x) (h2 : x ≤ z) (h3 : z ≤ I.e) : transAt W I u x z = (tr (I.file W u) I.a I.b x z : ℤ) := by
  unfold transAt transfer
  rw [if_pos h2]
  have hm : ∀ c, c ∈ ptsOf W I u ↔ c ∈ (I.sub ⟨I.d, I.d, I.e, I.e⟩ u).pop W u := fun c => by
    rw [Clock.mem_pts]; exact Iff.rfl
  have h := Ind.Logs.score_list (I := I) (b := ⟨I.d, I.d, I.e, I.e⟩) hW (pts_ok hW).1 hm h1 h3
  rw [h]; rfl

theorem trans_range (hW : W.Ok b) {x z : ℤ} (h2 : x ≤ z) : 0 ≤ transAt W I u x z ∧ transAt W I u x z ≤ z - x := by
  unfold transAt transfer
  rw [if_pos h2]
  exact ⟨RangeLIS.Curve.score_pos _ _ _, score_heights (pts_ok hW).1 (pts_ok hW).2 (u := (I.a, x)) (v := (I.b, z)) h2⟩

/-- The crossing of the library, for one date. -/
def lowRect (W : Truth) (I : Place) (C : CalcData) (μ : ℤ) (u : ℕ) : Curve.Low := ⟨C.t, C.cut, I.d, μ, I.e, I.file W u, []⟩

theorem lowRect_ok (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) : (lowRect W I C μ u).Ok :=
  ⟨Ind.file_one hW I u, trivial, hc.2.2, hμ⟩

/-- `F^f_i(x)` in the words of the library. -/
def lowF (W : Truth) (I : Place) (C : CalcData) (μ : ℤ) (u f : ℕ) : Mat := (lowRect W I C μ u).row.F f false

theorem divider_eq (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {x : ℤ} (h : I.d ≤ x) : (lowRect W I C μ u).q false x = dividerAt W I μ u x := by
  show (tr (I.file W u) (C.cut 0) (C.cut C.t) (min x μ) μ : ℤ) = transAt W I u (min x μ) μ
  rw [hc.2.1.1, hc.2.1.2, sweep_trans hW (by omega) (min_le_right _ _) hμ.2]

theorem input_eq (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {i x : ℤ} (hi : I.d ≤ i) (hx : I.d ≤ x) : lowF W I C μ u 0 i x = inputAt W I μ u i x := by
  unfold lowF
  rw [Low.empty_prefix (Z := lowRect W I C μ u) false hx, divider_eq hW hc hμ hi, divider_eq hW hc hμ hx]; rfl

/-- **The profiles of the contract are those of the library.** -/
theorem sweep_fam (hW : W.Ok b) (hI : I.Ok W) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {f : ℕ} (hf : f ≤ C.t) {i x : ℤ} (hi : I.d ≤ i ∧ i ≤ μ) (hx : I.d ≤ x ∧ x ≤ I.e) : (lowCalc W I C μ).F u f i x = lowF W I C μ u f i x := by
  cases f with
  | zero => exact (input_eq hW hc hμ hi.1 hx.1).symm
  | succ f =>
    set J : Place := ⟨I.g, I.a, C.cut (f + 1), I.d, I.e, I.D₀⟩ with hJ
    have L : (lowCalc W I C μ).F u (f + 1) i x = mx I.d I.e fun s => inputAt W I μ u i s + transAt W J u s x := rfl
    have R : lowF W I C μ u (f + 1) i x = fam (I.file W u) (C.cut 0) (C.cut C.t) (C.cut (f + 1)) I.d μ i x := rfl
    have art : ∀ s, I.d ≤ s → PaperText.Below.art (divider (I.file W u) (C.cut 0) (C.cut C.t) μ) i s = inputAt W I μ u i s := fun s h => by
      rw [← input_eq (C := C) hW hc hμ hi.1 h]; exact (Low.empty_prefix (Z := lowRect W I C μ u) false h).symm
    have sc : ∀ s, I.d ≤ s → s ≤ x → transAt W J u s x = (tr (I.file W u) (C.cut 0) (C.cut (f + 1)) s x : ℤ) := fun s h1 h2 => by
      rw [hc.2.1.1]; exact sweep_trans (I := J) hW h1 h2 hx.2
    have low : ∀ s, I.d ≤ s → s ≤ x → inputAt W I μ u i s + transAt W J u s x ≤ lowF W I C μ u (f + 1) i x := fun s h1 h2 => by
      rw [R, ← art s h1, sc s h1 h2]; exact Low.le_fam h1 h2
    have rng := place_range hI
    rw [L]
    refine le_antisymm (mx_le (by omega) fun s h1 h2 => ?_) ?_
    · by_cases c : s ≤ x
      · exact low s h1 c
      · have a := low I.d le_rfl hx.1
        have p := (trans_range (I := J) (u := u) hW hx.1).1
        have q : -(W.n : ℤ) ≤ inputAt W I μ u i I.d := by
          have a1 := (trans_range (I := I) (u := u) hW (min_le_right i μ)).1
          have a2 := (trans_range (I := I) (u := u) hW (min_le_right I.d μ)).2
          unfold inputAt dividerAt; omega
        have r : inputAt W I μ u i s ≤ 0 := min_le_left _ _
        have o := Om_wide W.n
        have e : transAt W J u s x = -Om W.n * (s - x) := by unfold transAt transfer; rw [if_neg c]
        beta_reduce; rw [e]; nlinarith
    · rw [R]
      obtain ⟨s, s1, s2, s3⟩ := Low.fam_mem (I.file W u) (C.cut 0) (C.cut C.t) (C.cut (f + 1)) μ i hx.1
      rw [s3, art s s1, ← sc s s1 s2]
      exact le_mx (f := fun s => inputAt W I μ u i s + transAt W J u s x) s1 (by omega)

/-- One group. -/
theorem low_next (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {f : ℕ} (hf : f < C.t) {i j : ℤ} (hi : I.d ≤ i ∧ i ≤ μ) (hj : I.d ≤ j ∧ j ≤ I.e) :
    lowF W I C μ u (f + 1) i j = mx I.d j fun x => lowF W I C μ u f i x + transAt W (C.slab I (f + 1)) u x j := by
  have g := (Low.good (lowRect_ok (u := u) hW hc hμ) le_rfl).next f hf false i j (feas_full.2 ⟨hi, hj⟩)
  refine g.trans (mx_congr fun x h1 h2 => ?_)
  rw [sweep_trans (I := C.slab I (f + 1)) hW h1 h2 hj.2]; rfl

/-- The change from one input to the next. -/
theorem low_shaped (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {f : ℕ} (hf : f ≤ C.t) :
    Shaped I.d μ I.d I.e (fun i => (lowRect W I C μ u).q false i ≠ (lowRect W I C μ u).q false (i - 1)) (lowF W I C μ u f) :=
  ⟨fun x x1 _ => Low.steps (Z := lowRect W I C μ u) false f I.d x1, fun i i1 i2 h x _ _ => (Low.names (lowRect_ok hW hc hμ) false hf ⟨i1, i2⟩).1 (not_not.1 h) x,
    fun i i1 i2 h => ((Low.names (lowRect_ok hW hc hμ) false hf ⟨i1, i2⟩).2 h).2⟩

/-- `T(d, e) ≤ V` is the bound of the library. -/
theorem low_bound (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {V : ℕ} (hV : transAt W I u I.d I.e ≤ V) : (lowRect W I C μ u).T false I.d I.e ≤ V := by
  have e : (lowRect W I C μ u).T false I.d I.e = (tr (I.file W u) (C.cut 0) (C.cut C.t) I.d I.e : ℤ) := rfl
  rw [e, hc.2.1.1, hc.2.1.2, ← sweep_trans hW le_rfl (by omega) le_rfl]; exact hV

/-- "it grows by `0` or `1`, at most `V'` times." -/
theorem low_total (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {V : ℕ} (hV : transAt W I u I.d I.e ≤ V) {f : ℕ} (hf : f ≤ C.t) : lowF W I C μ u f I.d I.e - lowF W I C μ u f I.d I.d ≤ V := by
  have a1 := (Low.bounds (lowRect_ok (u := u) hW hc hμ) false (low_bound hW hc hμ hV) hf I.d (x := I.e) ⟨by show I.d ≤ I.e; omega, le_rfl⟩).2
  have a2 : 0 ≤ lowF W I C μ u f I.d I.d := by
    refine le_trans ?_ (Low.le_fam (P := I.file W u) (x₀ := C.cut 0) (x₁ := C.cut C.t) (y := C.cut f) (a := I.d) (μ := μ) (i := I.d) le_rfl (le_refl I.d))
    rw [Low.tr_same]; unfold PaperText.Below.art; omega
  have a1 : lowF W I C μ u f I.d I.e ≤ V := a1
  omega

theorem low_drops (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {V : ℕ} (hV : transAt W I u I.d I.e ≤ V) :
    ∃ D : Finset ℤ, D.card ≤ V ∧ ∀ i, I.d < i → i ≤ μ → (lowRect W I C μ u).q false i ≠ (lowRect W I C μ u).q false (i - 1) → i ∈ D :=
  ⟨_, Low.drops (lowRect_ok (u := u) hW hc hμ) false (low_bound hW hc hμ hV), fun i i1 i2 h => Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨i1, i2⟩, h⟩⟩

/-- The range of a profile: it grows by at most one in a step. -/
theorem low_spread (hI : I.Ok W) {f : ℕ} (i : ℤ) {x y : ℤ} (hx : I.d ≤ x ∧ x ≤ I.e) (hy : I.d ≤ y ∧ y ≤ I.e) : lowF W I C μ u f i x - lowF W I C μ u f i y ≤ W.n := by
  have rng := place_range hI
  have up : ∀ k : ℕ, ∀ y, I.d ≤ y → lowF W I C μ u f i y ≤ lowF W I C μ u f i (y + k) ∧ lowF W I C μ u f i (y + k) ≤ lowF W I C μ u f i y + k := fun k y h => by
    induction k with
    | zero => simp
    | succ k ih =>
      have s : lowF W I C μ u f i (y + k) ≤ lowF W I C μ u f i (y + k + 1) ∧ lowF W I C μ u f i (y + k + 1) ≤ lowF W I C μ u f i (y + k) + 1 := Low.steps (Z := lowRect W I C μ u) false f i (x := y + k) (by show I.d ≤ y + k; omega)
      push_cast; rw [← add_assoc]; omega
  rcases le_total x y with c | c
  · have := (up (y - x).toNat x hx.1).1
    rw [show x + ((y - x).toNat : ℤ) = y by omega] at this; omega
  · have := (up (x - y).toNat y hy.1).2
    rw [show y + ((x - y).toNat : ℤ) = x by omega] at this; omega

/-- "By lem:artificial the last profiles are the scores that we want." -/
theorem low_last (hW : W.Ok b) (hc : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) {i z : ℤ} (hi : I.d ≤ i ∧ i ≤ μ) (hz : μ ≤ z ∧ z ≤ I.e) : lowF W I C μ u C.t i z = transAt W I u i z := by
  refine (Low.exact (lowRect_ok (u := u) hW hc hμ) false hi hz.1).trans ?_
  rw [sweep_trans hW hi.1 (by omega) hz.2, ← hc.2.1.1, ← hc.2.1.2]; rfl

end RangeLIS.Short
