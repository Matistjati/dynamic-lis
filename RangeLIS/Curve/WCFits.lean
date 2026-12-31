import RangeLIS.Curve.WCItems
import RangeLIS.Curve.WCMove
import RangeLIS.Curve.TTriangle
import RangeLIS.Curve.TClock

/-!
# The captured terms are what O3 needs

**Paper:** `lem:opening`.

O3, item 1, for one term of the capture.
* `flat_fits`: "For an ordinary term use R2 on its sites with the fixed raw scores": the raw score of the date, continued behind the diagonal; the low crossing has no such pair.
* `layer_fits`: "For each nonempty high layer …": the two legs of the date with the extensions of H; "On the first product every pivot admits the first site" since the pivots lie in the span of the cell; `far`, `far'`: the slope is more than `4 n`, names differ by at most `2 n`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.PaperText.Below (OneEach pl mem_pl pl_sorted ch_eq_score tr)
open DynLIS.CubeOuter (lg)
open WaveLIS

variable {B K : ℕ} {W : Truth} {I : Place}

/-! ### Points with different heights -/

theorem file_one (hW : W.Ok B) (I : Place) (t : ℕ) : OneEach (I.file W t) := (PaperText.Below.ptsAt_run hW.run hW.one I.g (le_refl t)).1

/-- A list of points in the order of the slots, all from the file: different heights. -/
theorem heights_differ {Z : List Point} {P : Finset (ℤ × ℤ)} (hP : OneEach P) (hZ : Sorted Z) (hs : ∀ c ∈ Z, c ∈ P) : (Z.map Prod.snd).Nodup := by
  have n : Z.Nodup := List.Pairwise.imp (fun h e => by rw [e] at h; exact lt_irrefl _ h) hZ
  exact List.Nodup.map_on (fun c hc c' hc' e => hP c (hs c hc) c' (hs c' hc') (Or.inr e)) n

/-- Heights in `(d, e]`, all different: at most `e - d` points. -/
theorem few_points {Z : List Point} {d e : ℤ} (h : (Z.map Prod.snd).Nodup) (hd : ∀ c ∈ Z, d < c.2 ∧ c.2 ≤ e) (hde : d ≤ e) : (Z.length : ℤ) ≤ e - d := by
  have := few_heights h hde
  rwa [List.filter_eq_self.2 fun c hc => decide_eq_true (hd c hc)] at this

/-! ### A flat term -/

theorem feas_half {z : Box} {x j : ℤ} : (One.half z).Feas x j ↔ (z.r₁ ≤ x ∧ x ≤ z.r₂) ∧ (z.c₁ ≤ j ∧ x ≤ j) ∧ j ≤ z.c₂ := by
  simp only [One.half, Shape.Feas, Shape.Row, max_le_iff]; omega

/-- **The raw score with its extension is a first leg**, to the vertices `(b, j)`. -/
theorem steep_vals (hW : W.Ok B) {z : Box} {t : ℕ} {e : Entry} {Λ : ℤ} (he : e.Reads (One.half z) (I.score W t) K) {x j : ℤ} (h1 : z.r₁ ≤ x ∧ x ≤ z.r₂) (h2 : z.c₁ ≤ j ∧ j ≤ z.c₂) :
    (steepT Λ e x j).val = legFirst (pl (I.file W t)) I.a (fun j => (I.b, j)) Λ x j ∧ (steepT Λ e x j).cost ≤ K + 1 ∧ (x ≤ j → (steepT Λ e x j).val = I.score W t x j) := by
  simp only [steepT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, legFirst]
  by_cases c : x ≤ j
  · obtain ⟨a1, a2⟩ := he x j (feas_half.2 ⟨h1, ⟨h2.1, c⟩, h2.2⟩)
    rw [ite_eq_left c, ite_eq_left c, ite_eq_left c, a1]
    refine ⟨?_, by omega, fun _ => rfl⟩
    exact ch_eq_score (file_one hW I t).slotInj _ _
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c]
    exact ⟨rfl, by omega, fun k => absurd k c⟩

theorem flat_fits (hW : W.Ok B) (hI : I.Ok W) {C : Term} {t h : ℕ} {e : Entry} (hp : C.dom.Proper) (hd : I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e) (hh : W.n < 2 ^ h ∧ h ≤ lg W.n) (he : e.Reads (One.half C.dom) (I.score W t) K) :
    (∀ x j, (One.half C.dom).Feas x j → valsOf (flatOf W.n h C e).a x j = I.score W t x j) ∧ (flatOf W.n h C e).Fits (valsOf (flatOf W.n h C e).a) W.n (K + 1) (2 * W.n) := by
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  have hl := hI.labels
  have ho := file_one hW I t
  have hZ : Sorted (pl (I.file W t)) := pl_sorted ho.slotInj
  have hn := heights_differ ho hZ fun c hc => mem_pl.1 hc
  have key := fun {x j : ℤ} (h1 : C.dom.r₁ ≤ x ∧ x ≤ C.dom.r₂) (h2 : C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂) => steep_vals (I := I) hW (Λ := 4 * W.n + 4) he h1 h2
  have L0 : (1 : ℤ) ≤ 4 * W.n + 4 := by omega
  have hm : Marks I.a I.b C.dom.c₁ C.dom.c₂ fun j => (I.b, j) := ⟨fun _ _ _ => ⟨hI.slab.2.1, le_rfl⟩, fun i j _ _ hij => ⟨le_rfl, hij⟩⟩
  have pw : ((W.n : ℕ) : ℤ) < 2 ^ h := by exact_mod_cast hh.1
  refine ⟨fun x j f => ?_, ?_, p3, ?_, fun x j f hx => ?_⟩
  · obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := feas_half.1 f
    exact (key a1 ⟨a2, a4⟩).2.2 a3
  · refine ⟨⟨le_rfl, ?_⟩, ⟨p1, ?_, ?_⟩, ⟨p2, ?_⟩, ?_⟩ <;> simp only [Low.Plain.slab, Low.oneSlab, flatOf] <;> omega
  · refine ⟨⟨rfl, rfl⟩, fun x j f => ?_, ?_, fun x y j f f' hxy => ?_⟩
    · have f := feas_full.1 f
      exact ⟨rfl, (key f.1 f.2).2.1⟩
    · exact rising_same (first_rising hZ hn hm L0 _ _) fun x j f => (key (feas_full.1 f).1 (feas_full.1 f).2).1
    · have f := feas_full.1 f
      have f' := feas_full.1 f'
      have := leg_anti (Z := pl (I.file W t)) (a := I.a) (L := 4 * W.n + 4) (mk := fun j => (I.b, j)) (p := j) hZ (by omega) hI.slab.2.1 hxy
      change (steepT _ e y j).val ≤ (steepT _ e x j).val
      rw [(key f.1 f.2).1, (key f'.1 f'.2).1]; exact this
  · have f := feas_full.1 f
    have f0 : C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂ := f.2
    change (steepT _ e x j).val + _ < (steepT _ e C.dom.r₁ j).val
    rw [(key f.1 f0).1, (key ⟨le_rfl, p1⟩ f0).1]
    unfold legFirst
    rw [ite_eq_right (not_le.2 hx), ite_eq_left (p3.trans f0.1)]
    have := score_pos (pl (I.file W t)) (I.a, C.dom.r₁) (I.b, j)
    have : (4 * (W.n : ℤ) + 4) * 1 ≤ (4 * W.n + 4) * (x - j) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    dsimp only
    linarith

/-! ### A layer -/

variable {N : Num} {M : Meaning} {Y : Depth} {T : TermKit} {D : ℕ} {g : Gen} {C : Term}

theorem layer_fits (hW : W.Ok B) (hI : I.Ok W) (H : HighTerm N K W I M Y T D g C) {t : ℕ} (ht : I.Serving W M.G g D t) {γ : ℕ} {l : StandLayer} (hl : (T.stand C)[γ]? = some l) (hp : l.p₀ ≤ l.p₁) :
    (layerOf T C γ l (T.leg (T.grab C t).val γ)).Fits (Y.A C l t) (Y.C C l t) (Y.ht C l) W.n K (2 * W.n) := by
  have hm : l ∈ T.stand C := List.mem_of_getElem? hl
  obtain ⟨_, st⟩ := H.stand
  obtain ⟨-, x1, z1, x2, z2⟩ := st.some
  obtain ⟨⟨-, q1, q2⟩, q3, q4, q5⟩ := st.axes l hm
  obtain ⟨mk, ⟨L1, -⟩, pt, ge⟩ := H.geo
  obtain ⟨m1, m2, m3, m4⟩ := ge γ l hl
  obtain ⟨pt1, pt2, -⟩ := pt t ht
  obtain ⟨g1, g2⟩ := m4 t ht
  obtain ⟨r1, r2⟩ := (H.grab t ht).2 γ l hl
  obtain ⟨e0, lA, lC⟩ := st.legs l hm
  have s1 := (lA.path t t (e0 ▸ ht.1) le_rfl ht.2).rising.1
  have s2 := (lC.path t t (e0 ▸ ht.1) le_rfl ht.2).rising.1
  have ap := H.apart
  have hll := hI.labels
  set Z := (T.pts C t).val with eZ
  have hZ : Sorted Z := pt2
  have hn : (Z.map Prod.snd).Nodup := heights_differ (file_one hW I t) hZ fun c hc => (Finset.mem_filter.1 ((pt1 c).1 hc).1).1
  have hz : (Z.length : ℤ) ≤ W.n := (few_points hn (d := I.d) (e := I.e) (fun c hc => (Finset.mem_filter.1 ((pt1 c).1 hc).1).2.2) hll.2.1).trans (by omega)
  have in0 : ∀ q, l.p₀ ≤ q → q ≤ l.p₁ → C.dom.r₁ < Y.ht C l q := fun q h1 h2 => by have := m2 q h1 h2; rw [this.2.2.1]; exact this.2.2.2.1
  have a0 : ∀ q, l.p₀ ≤ q → q ≤ l.p₁ → 0 ≤ Y.A C l t C.dom.r₁ q ∧ Y.A C l t C.dom.r₁ q ≤ W.n := fun q h1 h2 => by
    rw [g1 _ q le_rfl x1 h1 h2, legFirst, ite_eq_left (by have := in0 q h1 h2; rw [(m2 q h1 h2).2.2.1] at this; exact this.le)]
    exact ⟨score_pos _ _ _, (score_le_length _ _ _).trans hz⟩
  refine ⟨⟨⟨le_rfl, ?_⟩, ⟨x1, x2, q3⟩, ⟨hp, q1⟩, q5⟩, ⟨x1.trans ap, z1, z2⟩, ⟨⟨rfl, rfl⟩, r1, s1, fun x y p f f' hxy => ?_⟩, r2, s2, fun p h1 h2 => ?_, fun p q h1 h2 h3 => ?_, fun p h1 h2 => (in0 p h1 h2).le, fun x p f hx => ?_, fun p q j f f' h1 h2 => ?_⟩
  · simp only [Low.Layered.slab, Low.oneSlab]; omega
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := feas_full.1 f
    obtain ⟨⟨b1, b2⟩, -, -⟩ := feas_full.1 f'
    rw [g1 y p b1 b2 a3 a4, g1 x p a1 a2 a3 a4]
    exact leg_anti hZ (by omega) (m1.col p a3 a4).1 hxy
  · obtain ⟨a1, a2, a3, -⟩ := m2 p h1 h2
    simp only [layerOf, heightT, val_bind, cost_bind, val_pure, cost_pure, a1, a3]
    exact ⟨trivial, a2⟩
  · obtain ⟨k, rfl⟩ := Int.le.dest h2
    clear h2
    induction k with
    | zero => simp
    | succ k ih =>
      have h3' : p + (k : ℤ) < l.p₁ := by have h3 : p + ((k + 1 : ℕ) : ℤ) ≤ l.p₁ := h3; push_cast at h3; omega
      have h1' : l.p₀ ≤ p := h1
      refine (ih h3'.le).trans ?_
      have := m3 (p + k) (by omega) h3'
      rw [(m2 (p + k) (by omega) h3'.le).2.2.1, show p + ((k + 1 : ℕ) : ℤ) = p + k + 1 by push_cast; ring, (m2 (p + k + 1) (by omega) (by omega)).2.2.1]
      exact this.le
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := feas_full.1 f
    have h0 := (a0 p a3 a4).1
    have e := (m2 p a3 a4).2.2.1
    rw [e] at hx
    change Y.A C l t x p + _ < Y.A C l t C.dom.r₁ p
    rw [g1 x p a1 a2 a3 a4, legFirst, ite_eq_right (not_le.2 hx)]
    have : T.ext * 1 ≤ T.ext * (x - (mk γ p).2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := feas_full.1 f
    obtain ⟨⟨b1, b2⟩, -, -⟩ := feas_full.1 f'
    have h0 := (a0 p a1 a2).1
    have h0' := (a0 q b1 b2).2
    rw [(m2 p a1 a2).2.2.1] at h1
    rw [(m2 q b1 b2).2.2.1] at h2
    change Y.A C l t C.dom.r₁ q + _ + _ < Y.A C l t C.dom.r₁ p + _
    rw [g2 q j b1 b2 a3 a4, g2 p j a1 a2 a3 a4, legSecond, legSecond, ite_eq_right (not_le.2 h2), ite_eq_left h1]
    have := score_pos Z (mk γ p) (I.b, j)
    have : T.ext * 1 ≤ T.ext * ((mk γ q).2 - j) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith

end RangeLIS.Curve.Ind
