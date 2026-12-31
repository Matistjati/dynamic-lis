import RangeLIS.Curve.APlay
import RangeLIS.Curve.CInvM
import RangeLIS.Curve.UFFrDefs

/-!
# The logs in the state of the composition: `LogsPart`

**Paper:** `lem:regions`, `def:group`.

"The logs in the state are the life of the logs alone", with `mk := mkOf W r`: the generations of the final state, by their birth.  Everything is in the invariant of CInv: `Track.logs`, `Track.all`, `Known.named`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {K K₂ S κ₀ : ℕ} {r : Script (composeMake T B N A A')} {Y : Spec (composeMake T B N A A')}

theorem logged_of (hr : r.Right Y W S κ₀) (hF : Fresh T A A' W r.I N r.now K) (hK : Known T W r.I N r.now r.Z (mkOf W r) K K₂ (meaning W r).G) : Logged W r K (mkOf W r) where
  named _ hm := Logs.named_mono hK.named hm
  logs k D hk := by
    obtain ⟨H, h⟩ := track_run hr hF hK.logs k hk.le.1
    rw [upto_clock hr hk] at h
    exact h.logs
  new m D v hm := by
    have hl : m < r.cs.length := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨H, h⟩ := track_run hr hF hK.logs m hl.le
    obtain ⟨H', h'⟩ := track_run hr hF hK.logs (m + 1) hl
    obtain ⟨c1, c2⟩ := clock_get hr hm
    have e := (event_loc hr.span.1 c1).1
    rw [c2] at h'
    have a := h.all
    have a' := h'.all
    rw [List.range_succ, List.flatMap_append, ← a, List.flatMap_singleton] at a'
    have k := congrArg (List.drop (r.play W.seed m).gens.size) a'
    rw [List.drop_left' (by rw [List.length_map]; exact bases_len _)] at k
    rw [e, ← k]
    unfold bases
    rw [List.map_map, List.map_drop]; rfl

/-- **The logs of the composition are those of the tool alone.** -/
theorem logs_part (hl : LogOk B T.log) (hc : CutOk B T.cut) (hs : SmallOk B T.small) : LogsPart B T := by
  obtain ⟨b₁, h₁⟩ := fresh_of hc hs; obtain ⟨b₃, h₃⟩ := known_of hl
  refine ⟨b₁ + b₃ + 1, fun p st κ₀ K₁ K' A A' Z Z' W r hB hS _ => ?_⟩
  obtain ⟨hW, hn⟩ := hS.truth
  have hr := hS.right
  have hF := h₁ p st κ₀ K₁ K' A A' W r.I r.now (bigLess hB (by omega)) hW hn hr.place hr.span.2
  have le : κ₀ ≤ K' := by
    have hL := one_le_bits p.n
    have hK : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
    exact hB.read.2.trans (((Nat.le_self_pow (Nat.succ_ne_zero (b₁ + b₃)) K₁).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))).trans hB.up)
  have hK := h₃ p st κ₀ K' ((2 * bits p.n) ^ (b₁ + b₃ + 1) * K' ^ (b₁ + b₃ + 1)) A A' W r _ _ (bigLess ⟨hB.par, hB.deep, hB.place, ⟨hB.read.1, le⟩, le_rfl⟩ (by omega)) hW hn hr hF
  exact ⟨mkOf W r, logged_of hr hF hK⟩

end RangeLIS.Curve.Ind.Comp
