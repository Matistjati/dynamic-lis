import RangeLIS.Short.AdvanceDefs
import RangeLIS.Short.FixedScene

/-!
# Short proof: the static scores of the birth, at every cut

**Paper:** `lem:static-scores` for the profiles at all cuts; the birth of a leg calculation ("the profiles at all cuts are scores from the sources to vertices").

`born_leg`, `born_trans`: the extended scores from the sources, or from the western border, to `(c, z)` for every slot `c`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)
open RangeLIS.Short.Bottom (pts_fit Srcs)

variable {b : ℕ} {W : Truth} {I : Place}

/-- The slab has at most `12 n` slots, the range at most `n` heights. -/
theorem place_long (hW : W.Ok b) (hI : I.Ok W) : I.b - I.a ≤ (12 * W.n : ℕ) ∧ I.e - I.d ≤ (12 * W.n : ℕ) ∧ I.e - I.d ≤ W.n := by
  have h1 := hW.pos.2
  have h2 := hI.labels
  have h3 := hI.slab
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

theorem few_pts (hW : W.Ok b) (hI : I.Ok W) (D : ℕ) : (ptsOf W I D).length ≤ W.n := by
  have h := Clock.pts_few (J := I) (D := D) hW hI.labels.2.1
  have := hI.labels; omega

theorem big_twelve {β γ n : ℕ} (h : 2 * β + 1 ≤ γ) : 6 * L (12 * n) ^ β ≤ L n ^ γ := by
  have six := six_le n
  refine le_trans ?_ (pow_mono n h)
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul (L_twelve n β) six

/-- **Legs.** -/
theorem born_leg : ∃ a, ∀ {b : ℕ} {W : Truth} {I : Place} {src : List PaperText.Below.Pt} (i₀ : ℤ) (D : ℕ), W.Ok b → I.Ok W → Sources I src → let r := bornLegT I (Om W.n) (ptsOf W I D) src i₀
    r.cost ≤ L W.n ^ a * (1 + (ptsOf W I D).length + src.length) ∧
      ∀ c i z, I.a ≤ c → c ≤ I.b → i₀ ≤ i → i ≤ i₀ + src.length - 1 → (source' src i₀ i).1 ≤ c → I.d ≤ z → z ≤ I.e →
        (r.val c i z).val = legSecond (ptsOf W I D) c (source' src i₀) (Om W.n) i z ∧ (r.val c i z).cost ≤ L W.n ^ a := by
  obtain ⟨β, h₂⟩ := Fixed.scores_cut
  refine ⟨2 * β + 1, fun {b W I src} i₀ D hW hI hs => ?_⟩
  obtain ⟨l1, l2, -⟩ := place_long hW hI
  obtain ⟨d1, d2⟩ := h₂ (12 * W.n) (ptsOf W I D) src I.a I.b I.d I.e (pts_fit hW I D) (Srcs.fit hs.2) hI.slab.2.1 hI.labels.2.1 l1 l2
  have big := big_twelve (β := β) (γ := 2 * β + 1) (n := W.n) le_rfl
  have one : 1 ≤ L (12 * W.n) ^ β := L_one _ _
  intro r
  refine ⟨?_, fun c i z c1 c2 i1 i2 hv z1 z2 => ?_⟩
  · have e : r.cost = (LegRects.scoresT (ptsOf W I D) src I.a I.b I.d I.e).cost + (src.length + 1) := by simp [r, bornLegT]
    rw [e]
    have k1 := Nat.mul_le_mul_right (1 + (ptsOf W I D).length + src.length) big
    have k2 := Nat.mul_le_mul_right (1 + (ptsOf W I D).length + src.length) one
    rw [Nat.mul_assoc] at k1
    omega
  · have e : r.val c i z = if (source' src i₀ i).2 ≤ z then LegRects.legRead (LegRects.scoresT (ptsOf W I D) src I.a I.b I.d I.e).val src.length I.a c I.d i₀ i z else return -Om W.n * ((source' src i₀ i).2 - z) := by
      simp only [r, bornLegT, val_bind, val_toArrayL, val_pure, source']
      simp
    rw [e]
    unfold legSecond
    by_cases q : (source' src i₀ i).2 ≤ z
    · obtain ⟨r1, r2⟩ := d2 i₀ i c z i1 i2 hv c2 q z2
      rw [if_pos q, if_pos q]
      exact ⟨r1, by omega⟩
    · rw [if_neg q, if_neg q]
      exact ⟨rfl, by simp⟩

/-- **Transfers.** -/
theorem born_trans : ∃ a, ∀ {b : ℕ} {W : Truth} {I : Place} (D : ℕ), W.Ok b → I.Ok W → let r := bornTransT (Om W.n) (ptsOf W I D)
    r.cost ≤ L W.n ^ a * (1 + (ptsOf W I D).length) ∧
      ∀ c i z, I.a ≤ c → c ≤ I.b → I.d ≤ i → i ≤ I.e → I.d ≤ z → z ≤ I.e →
        (r.val c i z).val = transfer (ptsOf W I D) I.a c (Om W.n) i z ∧ (r.val c i z).cost ≤ L W.n ^ a := by
  obtain ⟨P, h₄⟩ := staticGood
  obtain ⟨β, k₄⟩ := LegRects.unit_square P
  refine ⟨2 * β + 1, fun {b W I} D hW hI => ?_⟩
  obtain ⟨d1, d2⟩ := h₄ (12 * W.n) (ptsOf W I D) I.a I.b I.d I.e (pts_fit hW I D) ((few_pts hW hI D).trans (by omega))
  have big := big_twelve (β := β) (γ := 2 * β + 1) (n := W.n) le_rfl
  have u := k₄ (12 * W.n) (12 * W.n) (by nlinarith)
  intro r
  refine ⟨?_, fun c i z c1 c2 i1 i2 z1 z2 => ?_⟩
  · have e : r.cost = (transferT (ptsOf W I D)).cost := by simp [r, bornTransT]
    rw [e]
    refine d1.trans (Nat.mul_le_mul (by omega) (by omega))
  · have e : r.val c i z = if i ≤ z then (transferT (ptsOf W I D)).val.readT i c z else return -Om W.n * (i - z) := by
      simp only [r, bornTransT, val_bind, val_pure]
    rw [e]
    unfold transfer
    by_cases q : i ≤ z
    · obtain ⟨r1, r2⟩ := d2 i c z q c1
      rw [if_pos q, if_pos q]
      exact ⟨r1, by omega⟩
    · rw [if_neg q, if_neg q]
      exact ⟨rfl, by simp⟩

end RangeLIS.Short
