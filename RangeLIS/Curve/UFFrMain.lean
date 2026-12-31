import RangeLIS.Curve.UFFrTree
import RangeLIS.Curve.UFFrSame
import RangeLIS.Curve.UFFrOwn

/-!
# `Frame` for the composition

**Paper:** `lem:regions`.

`frame_from : FrameFrom B T`.  The constant grows three times: `K₁` of the children, `K₂` of the terms (`Logged`), `K₃` of the logs, and `K'` pays for their sum.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ}

/-- **`Frame` for `compose T B`** from the life of the state and the contracts of the owners. -/
theorem frame_from : FrameFrom B T := by
  intro ⟨b₁, hL⟩ ⟨b₂, hM⟩ hlog hcut hsmall hhigh hlow
  obtain ⟨b₃, hT⟩ := told_of hlog
  obtain ⟨b₄, hP⟩ := terms_paid hcut hsmall
  obtain ⟨b₅, hK⟩ := kinds_of hcut hsmall hhigh hlow
  obtain ⟨b₆, h2⟩ := two_of hsmall hhigh hlow
  obtain ⟨b₇, hF⟩ := few_of hcut
  set c := b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + 2 with hc
  set d := c + 1 + c + (c + 1) * c with hd
  refine ⟨c + 1 + d + (c + 1) * d, fun p st κ₀ K₀ K₁ K' A A' Z Z' W r hB hK₀ kids hs _ => ?_⟩
  obtain ⟨K₂, le₂, B₂, B'⟩ := hB.two le_rfl
  obtain ⟨K₃, le₃, B₃, B₄⟩ := B'.two le_rfl
  have hr : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hs.right
  have L : Lived W r := hL p st κ₀ K₁ K₂ A A' Z Z' W r (B₂.lower (by omega)) hs trivial
  obtain ⟨mk, M⟩ : ∃ mk, Logged W r K₂ mk := hM p st κ₀ K₁ K₂ A A' Z Z' W r (B₂.lower (by omega)) hs trivial
  have hd' : c ≤ d := by omega
  obtain ⟨t, -, fx⟩ := hT p st κ₀ K₂ K' A A' Z Z' W r mk (B'.lower (by omega)) hs L M
  obtain ⟨t₃, ev, -⟩ := hT p st κ₀ K₂ K₃ A A' Z Z' W r mk (B₃.lower (by omega)) hs L M
  have two : AllTwo K' W r := h2 p st κ₀ K₀ K₂ K' K' A A' Z Z' W r (B'.lower (by omega)) (hK₀.trans le₂) kids hs L t.good
  have paid := hP p st κ₀ K₂ K₃ K' A A' Z Z' W r (B₃.lower (by omega)) hs L t.good
  have h1 : 1 ≤ st.N.S := by rw [hB.place.num.same.1]; exact hB.par.one.1
  have big : 1 ≤ K₃ ∧ 22 * K₃ ≤ K' := by
    have u := (B₄.lower (show 2 ≤ c by omega)).up
    have v := (B₄.lower (show 2 ≤ c by omega)).read
    have w := Logs.seven_le_bits p.n
    have x : 14 ^ 2 ≤ (2 * bits p.n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have k : 1 ≤ K₃ := by have := v.1.trans v.2; omega
    exact ⟨k, by nlinarith [Nat.mul_le_mul_right (K₃ ^ 2) x]⟩
  exact {
    shows := t.shows
    good := t.good
    levels := t.levels
    ruled := t.ruled
    start := t.start
    hold := t.hold
    few := hF p st κ₀ K₂ K' K' A A' Z Z' W r (B'.lower (by omega)) hs L t.good
    slopes := fun k D hk => slopes_of fx hk
    kinds := fun k D hk => hK p st κ₀ K₀ K₂ K' K' A A' Z Z' W r mk (B'.lower (by omega)) (hK₀.trans le₂) kids hs L M t k D hk
    same := fun k k' D D' hkk hk hk' s hs' g hg C hC => same_of two hkk hk hk' hs' hg hC
    log := t.log
    own := fun k D hk g hg => by
      obtain ⟨s, s1, s2⟩ := History.mem_made.1 hg
      obtain ⟨Qs, hR, -⟩ := t.ruled
      obtain ⟨a, b⟩ := paid s (s1.trans (Place.loc_mono hk.le.2.1 hk.le.2.2)) g s2
      exact own_num h1 big.1 big.2 a b (share_sum ev fx hr h1 t.good hR hk s1 s2)
    note := fun k D hk τ h0 ht x j a => note_of hr two t.good fx hk h0 ht x j a }

end RangeLIS.Curve.Ind.Comp
