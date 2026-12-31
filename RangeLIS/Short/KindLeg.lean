import RangeLIS.Short.KindBase

/-!
# The kinds of calculations, part 2: **`leg_calc`**, **`trans_calc`**

**Paper:** `sec:calculation` ("a leg calculation"), `lem:fixed` ("Names for a transfer").

"Higher sources lie further west, so (i) holds. (ii) is lem:steep (a), with one patch, and (eq:pass) and (iii) are lem:steep (b), (c)."  "The vertices `(a,x)` … are not an antichain … lem:steep speaks of one vertex at a time.  The proof of thm:calc uses nothing else about the names."

Both are one lemma, `source_calc`: names `i` are vertices `v i` by not decreasing heights and not increasing slots (`Northwest`), and the names from `fst f` on lie west of the cut `f`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS (Sorted score)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising Top)
open RangeLIS.BelowHalf.Ord (Northwest)

variable {b now : ℕ} {W : Truth} {I : Place} {C : CalcData}

theorem CalcData.CutsOk.mono (h : C.CutsOk I) {f g : ℕ} (a : f ≤ g) (c : g ≤ C.t) : C.cut f ≤ C.cut g := by
  induction g, a using Nat.le_induction with
  | base => exact le_rfl
  | succ g _ ih => exact (ih (by omega)).trans (h.2.2 g (by omega))

theorem CalcData.CutsOk.inside (h : C.CutsOk I) {f : ℕ} (c : f ≤ C.t) : I.a ≤ C.cut f ∧ C.cut f ≤ I.b := by
  have := h.mono (Nat.zero_le f) c
  have := h.mono c le_rfl
  have := h.2.1
  omega

theorem firsts_mono (h : ∀ f < C.t, C.fst (f + 1) ≤ C.fst f) {f g : ℕ} (a : f ≤ g) (c : g ≤ C.t) : C.fst g ≤ C.fst f := by
  induction g, a using Nat.le_induction with
  | base => exact le_rfl
  | succ g _ ih => exact (h g (by omega)).trans (ih (by omega))

/-- The calculation of the sources `v i`, whatever they are. -/
noncomputable def sourceCalc (W : Truth) (I : Place) (C : CalcData) (v : ℤ → PaperText.Below.Pt) : Calc := ⟨C, I, fun D f => legSecond (ptsOf W I D) (C.cut f) v (Om W.n)⟩

/-- **Vertices give a calculation.** -/
theorem source_calc {v : ℤ → PaperText.Below.Pt} (hW : W.Ok b) (hI : I.Ok W) (h : I.D₀ ≤ now ∧ now ≤ W.es.length) (cuts : C.CutsOk I)
    (suffix : (∀ f < C.t, C.fst (f + 1) ≤ C.fst f) ∧ C.fst 0 ≤ C.i₁ + 1 ∧ C.fst C.t ≤ C.i₁) (nw : Northwest (fun i => C.fst C.t ≤ i ∧ i ≤ C.i₁) v)
    (west : ∀ f ≤ C.t, ∀ i, C.fst f ≤ i → i ≤ C.i₁ → (v i).1 ≤ C.cut f) (high : ∀ i, C.fst C.t ≤ i → i ≤ C.i₁ → I.d ≤ (v i).2 ∧ (v i).2 ≤ I.e) : (sourceCalc W I C v).Ok W now := by
  have big := Om_big W.n
  have lab := hI.labels
  have wide : I.e - I.d < Om W.n := by omega
  have nwf : ∀ f ≤ C.t, Northwest (fun i => C.fst f ≤ i ∧ i ≤ C.i₁) v := fun f hf i j hi hj => by
    have := firsts_mono suffix.1 hf le_rfl
    exact nw i j ⟨by omega, hi.2⟩ ⟨by omega, hj.2⟩
  have rise : ∀ D, ∀ f ≤ C.t, Rising (full (C.fst f) C.i₁ I.d I.e) (legSecond (ptsOf W I D) (C.cut f) v (Om W.n)) := fun D f hf =>
    (steep_a_order (pts_fine hW).1 (pts_fine hW).2 (by omega) 0 0 I.d I.e (cuts.inside hf).1 (marks_ends (cuts.inside hf).1 0 0)).2.2.2 _ _ v (nwf f hf) (west f hf)
  have key : ∀ D, ∀ f, 1 ≤ f → f ≤ C.t → ∀ i, C.fst (f - 1) ≤ i → i ≤ C.i₁ → Top (full I.d I.e I.d I.e) (legSecond (ptsOf W I D) (C.cut (f - 1)) v (Om W.n) i) (transAt W (C.slab I f) D) (legSecond (ptsOf W I D) (C.cut f) v (Om W.n) i) ∧
      ∀ z x, I.d ≤ z → z ≤ I.e → IsLeast {x | BelowHalf.Meet.Wins (full I.d I.e I.d I.e) (legSecond (ptsOf W I D) (C.cut (f - 1)) v (Om W.n) i) (transAt W (C.slab I f) D) (legSecond (ptsOf W I D) (C.cut f) v (Om W.n) i) x z} x → x ≤ z := fun D f f1 f2 i i1 i2 => by
    rw [trans_part hW (I := I) (J := C.slab I f) ⟨rfl, rfl, rfl⟩ (cuts.inside (by omega : f - 1 ≤ C.t)).1 (cuts.inside f2).2]
    exact steep_c (pts_fine hW).1 (pts_fine hW).2 wide big.2 (west (f - 1) (by omega) i i1 i2) (cuts.mono (by omega) f2) (high i ((firsts_mono suffix.1 (by omega : f - 1 ≤ C.t) le_rfl).trans i1) i2)
  refine { place := ⟨hI, h⟩, cuts := cuts, suffix := suffix, pass := ?_, rise := fun D _ _ f hf => rise D f hf, event := ?_, grow := ?_, site := ?_ }
  · intro D _ _ f f1 f2 _
    refine ⟨rise D (f - 1) ((Nat.sub_le f 1).trans f2), ?_, fun i i1 i2 => (key D f f1 f2 i i1 i2).1⟩
    show Rising (full _ _ _ _) (transfer (ptsOf W (C.slab I f) D) (C.cut (f - 1)) (C.cut f) (Om W.n))
    exact (steep_a_order (pts_fine hW).1 (pts_fine hW).2 (by omega) I.d I.e I.d I.e (cuts.mono (by omega) f2) (marks_ends (cuts.mono (by omega) f2) 0 0)).1
  · intro D _ _ f hf
    exact Low.Path.more ((steep_a_path (dates_own hW (Nat.le_succ D)) (by omega) 0 0 I.d I.e (cuts.inside hf).1 (marks_ends (cuts.inside hf).1 0 0)).2.2.2 _ _ v (nwf f hf) (west f hf)) (Nat.le_mul_of_pos_left _ (by omega))
  · intro D _ _ f hf i z i1 i2 _ _
    exact source_grow (pts_fine hW).1 (pts_fine hW).2 (by omega) (west f hf i i1 i2) z
  · intro D _ _ f f1 f2 i z x i1 i2 z1 z2 hx
    exact (key D f f1 f2 i i1 i2).2 z x z1 z2 hx

/-! ### Legs -/

theorem source_get {src : List PaperText.Below.Pt} {i₀ i : ℤ} (h1 : i₀ ≤ i) (h2 : i ≤ i₀ + src.length - 1) : ∃ k : ℕ, ∃ hk : k < src.length, i = i₀ + k ∧ source' src i₀ i = src[k] :=
  ⟨(i - i₀).toNat, by omega, by omega, by unfold source'; exact List.getD_eq_getElem _ _ (by omega)⟩

theorem sources_nw {src : List PaperText.Below.Pt} {i₀ : ℤ} (hs : Sources I src) : Northwest (fun i => i₀ ≤ i ∧ i ≤ i₀ + src.length - 1) (source' src i₀) := fun i j hi hj hij => by
  obtain ⟨k, hk, rfl, e⟩ := source_get hi.1 hi.2
  obtain ⟨l, hl, rfl, e'⟩ := source_get hj.1 hj.2
  rw [e, e']
  rcases Nat.lt_or_ge k l with c | c
  · have := List.pairwise_iff_getElem.1 hs.2.2 k l hk hl c
    exact ⟨this.2, this.1.le⟩
  · obtain rfl : k = l := by omega
    exact ⟨le_rfl, le_rfl⟩

/-- **A leg calculation is a calculation** (the statement of `ClaimsCalc.lean` with `range`). -/
theorem leg_calc {src : List PaperText.Below.Pt} {i₀ : ℤ} (hW : W.Ok b) (hI : I.Ok W) (h : I.D₀ ≤ now ∧ now ≤ W.es.length) (cuts : C.CutsOk I) (hs : Sources I src)
    (last : C.i₁ = i₀ + src.length - 1) (sorts : C.Sorts (source' src i₀) i₀) :
    (legCalc W I C (source' src i₀)).Ok W now ∧ (∀ D i z, (legCalc W I C (source' src i₀)).F D C.t i z = legsAt W I src i₀ D i z) ∧
      ∀ D, I.D₀ ≤ D → D ≤ now → ∀ f < C.t, ∀ i z, (C.newShape I (f + 1)).Feas i z → (legCalc W I C (source' src i₀)).F D (f + 1) i z = legSecond (ptsOf W (C.slab I (f + 1)) D) (C.cut (f + 1)) (source' src i₀) (Om W.n) i z := by
  obtain ⟨s0, s1, range, s2⟩ := sorts
  have pos : 1 ≤ src.length := List.length_pos_of_ne_nil hs.1
  have t1 := cuts.1.1
  have ins : ∀ i, i₀ ≤ i → i ≤ C.i₁ → (I.a ≤ (source' src i₀ i).1 ∧ (source' src i₀ i).1 ≤ I.b) ∧ I.d ≤ (source' src i₀ i).2 ∧ (source' src i₀ i).2 ≤ I.e := fun i h1 h2 => by
    obtain ⟨k, hk, -, e⟩ := source_get h1 (last ▸ h2)
    rw [e]; exact hs.2.1 _ (List.getElem_mem hk)
  have west : ∀ f ≤ C.t, ∀ i, C.fst f ≤ i → i ≤ C.i₁ → (source' src i₀ i).1 ≤ C.cut f := fun f hf i h1 h2 => by
    rcases Nat.eq_zero_or_pos f with rfl | f1
    · omega
    · exact (s2 f f1 hf i ((range f hf).1.trans h1) h2).1 h1
  have suffix : ∀ f < C.t, C.fst (f + 1) ≤ C.fst f := fun f hf => by
    have r := range f hf.le
    by_cases c : C.fst f ≤ C.i₁
    · exact (s2 (f + 1) (by omega) hf _ r.1 c).2 ((west f hf.le _ le_rfl c).trans (cuts.2.2 f hf))
    · have := (range (f + 1) hf).2; omega
  refine ⟨source_calc hW hI h cuts ⟨suffix, by omega, by omega⟩ ?_ west ?_, fun D i z => ?_, fun D _ _ f hf i z k => ?_⟩
  · have := sources_nw (i₀ := i₀) hs
    rw [← last] at this
    rw [s1]; exact this
  · intro i h1 h2; exact (ins i (s1 ▸ h1) h2).2
  · show legSecond _ (C.cut C.t) _ _ i z = legSecond _ I.b _ _ i z
    rw [cuts.2.1.2]
  · obtain ⟨⟨k1, k2⟩, -⟩ := feas_full.1 k
    have r := range (f + 1) hf
    have r' := range f hf.le
    refine (leg_part hW (I := I) (J := C.slab I (f + 1)) ⟨rfl, rfl, rfl⟩ (cuts.inside hf.le).1 (cuts.inside hf).2 ?_ (le_refl (C.cut (f + 1))) _ z).symm
    show C.cut f ≤ _
    rcases Nat.eq_zero_or_pos f with rfl | f1
    · rw [cuts.2.1.1]; exact (ins i (r.1.trans k1) (by omega)).1.1
    · by_contra c
      have := (s2 f f1 hf.le i (r.1.trans k1) (by omega)).2 (by omega)
      omega

/-! ### Transfers -/

/-- **The calculation of lem:fixed for a transfer is a calculation** (the statement of `ClaimsCalc.lean`). -/
theorem trans_calc (hW : W.Ok b) (hI : I.Ok W) (h : I.D₀ ≤ now ∧ now ≤ W.es.length) (cuts : C.CutsOk I) (names : C.AllFirst I.d I.e) :
    (transCalc W I C).Ok W now ∧ ∀ D i z, (transCalc W I C).F D C.t i z = transAt W I D i z := by
  obtain ⟨n1, n2⟩ := names
  have lab := hI.labels
  have eq : ∀ D, ∀ f ≤ C.t, legSecond (ptsOf W I D) (C.cut f) (fun x => (I.a, x)) (Om W.n) = transAt W ⟨I.g, I.a, C.cut f, I.d, I.e, I.D₀⟩ D := fun D f hf =>
    (trans_part hW (I := I) (J := ⟨I.g, I.a, C.cut f, I.d, I.e, I.D₀⟩) ⟨rfl, rfl, rfl⟩ le_rfl (cuts.inside hf).2).symm
  have H := source_calc (now := now) (v := fun x => (I.a, x)) hW hI h cuts ⟨fun f hf => by rw [n2 _ hf, n2 _ hf.le], by rw [n2 0 (Nat.zero_le _)]; omega, by rw [n2 _ le_rfl]; omega⟩
    (fun i j _ _ hij => ⟨le_rfl, hij⟩) (fun f hf i _ _ => (cuts.inside hf).1) fun i h1 h2 => by rw [n2 _ le_rfl] at h1; exact ⟨h1, by omega⟩
  refine ⟨?_, fun D i z => by show transAt W ⟨I.g, I.a, C.cut C.t, I.d, I.e, I.D₀⟩ D i z = _; rw [cuts.2.1.2]⟩
  exact
    { place := H.place, cuts := H.cuts, suffix := H.suffix
      pass := fun D a c f f1 f2 k => by
        have := H.pass D a c f f1 f2 k
        change Product _ (legSecond _ _ _ _) _ (legSecond _ _ _ _) at this
        rw [eq D _ ((Nat.sub_le f 1).trans f2), eq D _ f2] at this; exact this
      rise := fun D a c f hf => by
        have := H.rise D a c f hf
        change Rising _ (legSecond _ _ _ _) at this
        rw [eq D _ hf] at this; exact this
      event := fun D a c f hf => by
        have := H.event D a c f hf
        change Path _ _ (legSecond _ _ _ _) (legSecond _ _ _ _) at this
        rw [eq D _ hf, eq (D + 1) _ hf] at this; exact this
      grow := fun D a c f hf i z i1 i2 z1 z2 => by
        have := H.grow D a c f hf i z i1 i2 z1 z2
        change legSecond _ _ _ _ i z ≤ legSecond _ _ _ _ i (z + 1) ∧ legSecond _ _ _ _ i (z + 1) ≤ legSecond _ _ _ _ i z + _ at this
        rw [eq D _ hf] at this; exact this
      site := fun D a c f f1 f2 i z x i1 i2 z1 z2 hx => H.site D a c f f1 f2 i z x i1 i2 z1 z2 (by
        show First _ (legSecond _ _ _ _) _ (legSecond _ _ _ _) i z x
        rw [eq D _ ((Nat.sub_le f 1).trans f2), eq D _ f2]; exact hx) }

end RangeLIS.Short
