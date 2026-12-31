import RangeLIS.Short.KindLeg

/-!
# The kinds of calculations, part 3: **`low_calc`**

**Paper:** `lem:artificial`, `lem:family`, `sec:low-calculation`.  Both lemmas are proved in `Curve/OFamily.lean`, for inputs with sites `x ≤ z` only.

| words of the text | here |
|---|---|
| "With the extended transfer a row `x > z` in (eq:pass) is worse than the row `z`, since `Ω > 1`; so the products are those of lem:family, and all best rows are at most `z`" | `low_fam`, `fam_top` |
| "(ii) is lem:family (b), and the profiles grow by `0` or `1` by lem:family (a)" | `fam_event`, `fam_steps` |
| "By lem:artificial the last profiles are the scores that we want" | `fam_exact` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS (Sorted score)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising Top Wins)
open RangeLIS.PaperText.Below (tr OneEach Ev art)
open RangeLIS.Curve.Low (fam divider slab fam_exact fam_empty fam_next fam_steps fam_rising fam_event tr_same)

variable {b now : ℕ} {W : Truth} {I : Place} {C : CalcData} {D : ℕ} {μ : ℤ}

/-- The extended transfer of a part of the slab, by the points of the calculation. -/
theorem trans_pop (hW : W.Ok b) {J : Place} (h : J.g = I.g ∧ J.d = I.d ∧ J.e = I.e) (h1 : I.a ≤ J.a) (h2 : J.b ≤ I.b) (x z : ℤ) : transAt W J D x z = if x ≤ z then (tr (I.pop W D) J.a J.b x z : ℤ) else -Om W.n * (x - z) := by
  rw [trans_part hW h h1 h2]; unfold transfer; rw [score_self' hW]; rfl

theorem input_art (hW : W.Ok b) (i x : ℤ) : inputAt W I μ D i x = art (divider (I.pop W D) I.a I.b μ) i x := by
  unfold inputAt dividerAt art divider
  rw [trans_pop hW (I := I) ⟨rfl, rfl, rfl⟩ le_rfl le_rfl, trans_pop hW (I := I) ⟨rfl, rfl, rfl⟩ le_rfl le_rfl, if_pos (min_le_right _ _), if_pos (min_le_right _ _)]

/-- **One passage of the family with the extended transfer**, and the least best site. -/
theorem fam_top {P : Finset PaperText.Below.Pt} (hP : OneEach P) {a₀ b₀ y y' d e Ω : ℤ} (hΩ : 2 ≤ Ω) (h1 : a₀ ≤ y) (h2 : y ≤ y') (i : ℤ) {T : Mat} (hT : ∀ x z, T x z = if x ≤ z then (tr P y y' x z : ℤ) else -Ω * (x - z)) :
    Top (full d e d e) (fam P a₀ b₀ y d μ i) T (fam P a₀ b₀ y' d μ i) ∧
      ∀ z x, d ≤ z → z ≤ e → IsLeast {x | Wins (full d e d e) (fam P a₀ b₀ y d μ i) T (fam P a₀ b₀ y' d μ i) x z} x → x ≤ z := by
  have hit : ∀ z, d ≤ z → z ≤ e → ∃ x, x ≤ z ∧ Wins (full d e d e) (fam P a₀ b₀ y d μ i) T (fam P a₀ b₀ y' d μ i) x z := fun z z1 z2 => by
    obtain ⟨x, x1, x2, q⟩ := High.mx_mem (f := fun x => fam P a₀ b₀ y d μ i x + slab P y y' x z) z1
    refine ⟨x, x2, feas_full.2 ⟨⟨x1, x2.trans z2⟩, z1, z2⟩, ?_⟩
    rw [hT, if_pos x2, fam_next hP h1 h2 z1, q]; rfl
  have far : ∀ (z : ℤ), d ≤ z → ∀ k : ℕ, fam P a₀ b₀ y d μ i (z + k) ≤ fam P a₀ b₀ y d μ i z + k := fun z hz k => by
    induction k with
    | zero => simp
    | succ k ih => have := (fam_steps P a₀ b₀ y μ i (a := d) (x := z + k) (by omega)).2; push_cast; rw [← add_assoc]; omega
  refine ⟨⟨fun x z f => ?_, fun z hz => ?_⟩, fun z x z1 z2 h => ?_⟩
  · obtain ⟨⟨x1, x2⟩, z1, z2⟩ := feas_full.1 f
    rw [hT, fam_next hP h1 h2 z1]
    have le : ∀ x, d ≤ x → x ≤ z → fam P a₀ b₀ y d μ i x + (tr P y y' x z : ℤ) ≤ High.mx d z fun x => fam P a₀ b₀ y d μ i x + slab P y y' x z := fun x h h' => High.le_mx (f := fun x => fam P a₀ b₀ y d μ i x + slab P y y' x z) h h'
    split_ifs with c
    · exact le x x1 c
    · have q := le z z1 le_rfl
      rw [tr_same] at q
      have f' := far z z1 (x - z).toNat
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at f'
      nlinarith
  · obtain ⟨z1, z2⟩ := col_full.1 hz
    obtain ⟨x, -, w⟩ := hit z z1 z2
    exact ⟨x, w.1, w.2⟩
  · obtain ⟨y, y1, w⟩ := hit z z1 z2
    exact (h.2 w).trans y1

/-- The profiles of the low calculation are those of lem:family. -/
theorem low_fam (hW : W.Ok b) (cuts : C.CutsOk I) (hde : I.d ≤ I.e) {f : ℕ} (hf : f ≤ C.t) (i : ℤ) {z : ℤ} (hz : I.d ≤ z ∧ z ≤ I.e) :
    (lowCalc W I C μ).F D f i z = fam (I.pop W D) I.a I.b (C.cut f) I.d μ i z := by
  have hP := Ind.Tall.pop_single hW I D
  cases f with
  | zero =>
    show inputAt W I μ D i z = _
    rw [cuts.2.1.1, fam_empty _ _ _ _ hz.1, input_art hW]
  | succ f =>
    have T := (fam_top (μ := μ) (b₀ := I.b) (d := I.d) (e := I.e) hP (Om_big W.n).2 le_rfl (cuts.inside hf).1 i
      (trans_pop hW (I := I) (J := ⟨I.g, I.a, C.cut (f + 1), I.d, I.e, I.D₀⟩) (D := D) ⟨rfl, rfl, rfl⟩ le_rfl (cuts.inside hf).2)).1
    show High.mx I.d I.e (fun s => inputAt W I μ D i s + _) = _
    refine le_antisymm (High.mx_le hde fun s s1 s2 => ?_) ?_
    · have := T.le s z (feas_full.2 ⟨⟨s1, s2⟩, hz⟩)
      rwa [fam_empty _ _ _ _ s1, ← input_art hW] at this
    · obtain ⟨s, q, e⟩ := T.hit z (col_full.2 hz)
      have q := (feas_full.1 q).1
      rw [fam_empty _ _ _ _ q.1, ← input_art hW] at e
      rw [← e]
      exact High.le_mx (f := fun s => inputAt W I μ D i s + transAt W ⟨I.g, I.a, C.cut (f + 1), I.d, I.e, I.D₀⟩ D s z) q.1 q.2

/-- **A low calculation is a calculation**; its last profiles (the statement of `ClaimsCalc.lean`). -/
theorem low_calc (hW : W.Ok b) (hI : I.Ok W) (h : I.D₀ ≤ now ∧ now ≤ W.es.length) (cuts : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) (names : C.AllFirst I.d μ) :
    (lowCalc W I C μ).Ok W now ∧ ∀ D, I.D₀ ≤ D → D ≤ now → ∀ i z, I.d ≤ i → i ≤ μ → μ ≤ z → z ≤ I.e → (lowCalc W I C μ).F D C.t i z = transAt W I D i z := by
  obtain ⟨n1, n2⟩ := names
  have hde := hI.labels.2.1
  have hP := fun D => Ind.Tall.pop_single hW I D
  have big := (Om_big W.n).2
  have eq := fun D f (hf : f ≤ C.t) i z (hz : I.d ≤ z ∧ z ≤ I.e) => low_fam (D := D) (μ := μ) hW cuts hde hf i hz
  have adm : ∀ f i i', (C.shape I f).Row i → (C.shape I f).Row i' → i ≤ i' → (C.shape I f).adm i ≤ (C.shape I f).adm i' := fun _ _ _ _ _ _ => le_rfl
  have fe : ∀ f i z, (C.shape I f).Feas i z → I.d ≤ z ∧ z ≤ I.e := fun f i z k => (feas_full.1 k).2
  have rise : ∀ D, ∀ f ≤ C.t, Rising (C.shape I f) ((lowCalc W I C μ).F D f) := fun D f hf => by
    refine Low.rising_congr (M := fam (I.pop W D) I.a I.b (C.cut f) I.d μ) ?_ (fun i z k => eq D f hf i z (fe f i z k)) (adm f)
    show Rising (full (C.fst f) C.i₁ I.d I.e) _
    rw [n1, n2 f hf]; exact fam_rising (hP D) (cuts.inside hf).1 _ _ _ _
  have key := fun D f (f1 : 1 ≤ f) (f2 : f ≤ C.t) i => fam_top (μ := μ) (b₀ := I.b) (d := I.d) (e := I.e) (hP D) big (cuts.inside (by omega : f - 1 ≤ C.t)).1 (cuts.mono (Nat.sub_le f 1) f2) i
    (trans_pop hW (I := I) (J := C.slab I f) (D := D) ⟨rfl, rfl, rfl⟩ (cuts.inside (by omega : f - 1 ≤ C.t)).1 (cuts.inside f2).2)
  have wins : ∀ D f (f1 : 1 ≤ f) (f2 : f ≤ C.t) i x z, Wins (full I.d I.e I.d I.e) ((lowCalc W I C μ).F D (f - 1) i) (transAt W (C.slab I f) D) ((lowCalc W I C μ).F D f i) x z ↔
      Wins (full I.d I.e I.d I.e) (fam (I.pop W D) I.a I.b (C.cut (f - 1)) I.d μ i) (transAt W (C.slab I f) D) (fam (I.pop W D) I.a I.b (C.cut f) I.d μ i) x z := fun D f f1 f2 i x z => by
    unfold Wins
    refine and_congr_right fun k => ?_
    obtain ⟨k1, k2⟩ := feas_full.1 k
    rw [eq D (f - 1) (by omega) i x k1, eq D f f2 i z k2]
  refine ⟨{ place := ⟨hI, h⟩, cuts := cuts, suffix := ⟨fun f hf => by show C.fst _ ≤ C.fst _; rw [n2 _ hf, n2 _ hf.le], by show C.fst _ ≤ C.i₁ + 1; rw [n2 0 (Nat.zero_le _)]; omega, by show C.fst C.t ≤ C.i₁; rw [n2 _ le_rfl]; omega⟩, pass := ?_, rise := fun D _ _ => rise D, event := ?_, grow := ?_, site := ?_ }, ?_⟩
  · intro D _ _ f f1 f2 _
    refine ⟨rise D (f - 1) ((Nat.sub_le f 1).trans f2), ?_, fun i _ _ => ?_⟩
    · show Rising (full _ _ _ _) (transfer (ptsOf W (C.slab I f) D) (C.cut (f - 1)) (C.cut f) (Om W.n))
      exact (steep_a_order (pts_fine hW).1 (pts_fine hW).2 (by omega) I.d I.e I.d I.e (cuts.mono (by omega) f2) (marks_ends (cuts.mono (by omega) f2) 0 0)).1
    · obtain ⟨t, -⟩ := key D f f1 f2 i
      refine ⟨fun x z k => ?_, fun z hz => ?_⟩
      · obtain ⟨k1, k2⟩ := feas_full.1 k
        show (lowCalc W I C μ).F D (f - 1) i x + _ ≤ (lowCalc W I C μ).F D f i z
        rw [eq D (f - 1) ((Nat.sub_le f 1).trans f2) i x k1, eq D f f2 i z k2]
        exact t.le x z k
      · obtain ⟨x, k⟩ := t.hit z hz
        exact ⟨x, (wins D f f1 f2 i x z).2 k⟩
  · intro D _ _ f hf
    show Path (C.shape I f) (3 * (I.own W D (D + 1)).length) ((lowCalc W I C μ).F D f) ((lowCalc W I C μ).F (D + 1) f)
    rcases Ind.Tall.pop_step hW I D with ⟨h1, h2⟩ | ⟨v, h1, h2⟩
    · have : (lowCalc W I C μ).F (D + 1) f = (lowCalc W I C μ).F D f := by
        have p : ∀ J : Place, J.g = I.g ∧ J.d = I.d ∧ J.e = I.e → I.a ≤ J.a → J.b ≤ I.b → transAt W J (D + 1) = transAt W J D := fun J j1 j2 j3 => by
          funext x z; rw [trans_pop hW j1 j2 j3, trans_pop hW j1 j2 j3, h2]
        have q : inputAt W I μ (D + 1) = inputAt W I μ D := by unfold inputAt dividerAt; rw [p I ⟨rfl, rfl, rfl⟩ le_rfl le_rfl]
        cases f with
        | zero => exact q
        | succ f => show joined _ _ _ = joined _ _ _; rw [q, p ⟨I.g, I.a, C.cut (f + 1), I.d, I.e, I.D₀⟩ ⟨rfl, rfl, rfl⟩ le_rfl (cuts.inside hf).2]
      rw [h1, this]; exact .refl (rise D f hf)
    · have ok : v.Ok (I.pop W D) ∧ I.pop W (D + 1) = v.app (I.pop W D) := by
        unfold Ev.Ok Ev.app
        split_ifs at h2 ⊢
        · exact ⟨⟨h2.1, h2.2 ▸ hP (D + 1)⟩, h2.2⟩
        · exact h2
      rw [h1]
      have p := fam_event (hP D) (cuts.inside hf).1 I.b I.d μ I.e ok.1
      rw [← ok.2] at p
      have s : C.shape I f = full I.d μ I.d I.e := by unfold CalcData.shape; rw [n1, n2 f hf]
      refine Path.both (adm f) (k := 3) (by rw [s]; exact p) (by omega) (fun i z k => eq D f hf i z (fe f i z k)) fun i z k => eq (D + 1) f hf i z (fe f i z k)
  · intro D _ _ f hf i z _ _ z1 z2
    have z1 : I.d ≤ z := z1
    have z2 : z < I.e := z2
    have := fam_steps (I.pop W D) I.a I.b (C.cut f) μ i z1
    rw [eq D f hf i z ⟨z1, z2.le⟩, eq D f hf i (z + 1) ⟨by omega, z2⟩]
    omega
  · intro D _ _ f f1 f2 i z x _ _ z1 z2 hx
    refine (key D f f1 f2 i).2 z x z1 z2 ⟨(wins D f f1 f2 i x z).1 hx.1, fun y hy => hx.2 ((wins D f f1 f2 i y z).2 hy)⟩
  · intro D _ _ i z i1 i2 z1 z2
    rw [eq D C.t le_rfl i z ⟨by omega, z2⟩, cuts.2.1.2, fam_exact (hP D) hI.slab.2.1 ⟨i1, i2⟩ z1, trans_pop hW (I := I) ⟨rfl, rfl, rfl⟩ le_rfl le_rfl, if_pos (by omega)]

end RangeLIS.Short
