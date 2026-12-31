import RangeLIS.Curve.KFromCell
import RangeLIS.Curve.ANum
import RangeLIS.Curve.UFFrame

/-!
# `Frame` for the composition: the forms that are proved here

**Paper:** `lem:regions`.

`Logged`: what the state knows of the logs, a second result of the invariant (`LogsPart`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)

/-! ### Constants -/

theorem Big.lower {B b b' : ℕ} {p : Par} {st : Stage} {κ₀ K K' : ℕ} (h : Big B b p st κ₀ K K') (hb : b' ≤ b) : Big B b' p st κ₀ K K' := by
  have hL := one_le_bits p.n
  have l : (2 * bits p.n) ^ b' ≤ (2 * bits p.n) ^ b := Nat.pow_le_pow_right (by omega) hb
  have hK : 1 ≤ K := (Nat.one_le_pow b _ (by omega)).trans (h.read.1.trans h.read.2)
  exact ⟨h.par.mono l, h.deep, h.place.mono l, ⟨l.trans h.read.1, h.read.2⟩, (Nat.mul_le_mul l (Nat.pow_le_pow_right hK hb)).trans h.up⟩

/-- **Two multiplications of the constant**, one after the other. -/
theorem Big.two {B b b₁ b₂ : ℕ} {p : Par} {st : Stage} {κ₀ K K' : ℕ} (h : Big B b p st κ₀ K K') (hb : b₁ + 1 + b₂ + (b₁ + 1) * b₂ ≤ b) :
    ∃ K₁, K ≤ K₁ ∧ Big B b₁ p st κ₀ K K₁ ∧ Big B b₂ p st κ₀ K₁ K' := by
  have hL := one_le_bits p.n
  have pw : ∀ {x y : ℕ}, x ≤ y → (2 * bits p.n) ^ x ≤ (2 * bits p.n) ^ y := fun {x y} => Nat.pow_le_pow_right (by omega)
  have hK : 1 ≤ K := (Nat.one_le_pow b _ (by omega)).trans (h.read.1.trans h.read.2)
  have le : K ≤ (2 * bits p.n) ^ (b₁ + 1) * K ^ (b₁ + 1) := (Nat.le_self_pow (by omega) K).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have h1 := h.lower (show b₁ + 1 ≤ b by omega)
  have h2 := h.lower (show b₂ ≤ b by omega)
  refine ⟨_, le, ⟨(h.lower (show b₁ ≤ b by omega)).par, h.deep, (h.lower (show b₁ ≤ b by omega)).place, (h.lower (show b₁ ≤ b by omega)).read, Nat.mul_le_mul (pw (by omega)) (Nat.pow_le_pow_right hK (by omega))⟩,
    h2.par, h2.deep, h2.place, ⟨h2.read.1, h2.read.2.trans le⟩, le_trans ?_ h.up⟩
  rw [Nat.mul_pow ((2 * bits p.n) ^ (b₁ + 1)), ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul (pw (by omega)) (Nat.pow_le_pow_right hK (by omega))

namespace Comp

/-! ### The logs of a state -/

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker}

abbrev fxNow (N : Num) (W : Truth) (I : Place) : Fix := ⟨N, W.seed, bits W.n, I⟩
/-- The logs of the group at the clock reading `m`, and the regions born until then. -/
abbrev logAt (T : Tools) (N : Num) (W : Truth) {A : Maker} (r : Script A) (mk : ℕ → List Gen) (m : ℕ) : T.log.St := T.log.at (fxNow N W r.I) r.Z (r.I.dated W r.I.D₀ r.now) mk m
abbrev plansOf (T : Tools) (N : Num) (W : Truth) {A : Maker} (r : Script A) (mk : ℕ → List Gen) : ℕ → List Plan := T.log.plans (fxNow N W r.I) r.Z (r.I.dated W r.I.D₀ r.now) mk

/-- **The logs in the state are the life of the logs alone**, with the generations `mk s` that the group has made at the clock reading `s`. -/
structure Logged (W : Truth) (r : Script (composeMake T B N A A')) (K : ℕ) (mk : ℕ → List Gen) : Prop where
  named : ∀ m ≤ r.I.loc W r.now, Named N.S K mk (plansOf T N W r mk) m
  logs : ∀ k D, r.Upto k D → (r.play W.seed k).logs = logAt T N W r mk (r.I.loc W D)
  new : ∀ m D v, r.cs[m]? = some (D, .event v) → (((r.play W.seed (m + 1)).gens.toList.drop (r.play W.seed m).gens.size).map fun x => x.b.g) = mk (r.I.loc W D)

/-- **To be supplied with `LivesPart`**. -/
def LogsPart (B : ℕ) (T : Tools) : Prop := FromFacts B (compose T B) (sense T B) (fun _ _ _ _ _ _ _ _ => True) fun _ K _ _ _ _ W r => ∃ mk, Logged W r K mk

/-! ### The part -/

/-- **What is proved in `UFFrMain.lean`.** -/
def FrameFrom (B : ℕ) (T : Tools) : Prop := LivesPart B T → LogsPart B T → LogOk B T.log → CutOk B T.cut → SmallOk B T.small → HighOk B T.high → LowOk B T.low → FramePart B (compose T B) (sense T B)

end RangeLIS.Curve.Ind.Comp
