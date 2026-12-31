import RangeLIS.Curve.DoorSizeCells
import RangeLIS.Curve.KSizeFindSelEnd

/-!
# The size of the stored numbers: the versions in the logs of the small cells, in the state of a group

**Paper:** `sec:formal`, "The size of the numbers".

`DoorSizeSmall.lean` leaves out the versions `_ver` of the terms and of the selectors, and `_turned`.  oc proved the bounds for one triangle through its life (`small_vers_in`).

* `VersSt`, `VersTm`: all these numbers of a small triangle, and of a term alone, are at most `M`.
* `SmallVersIn`: the same for every small triangle and every small term in the state of a group.
* **`state_vers`**: `SmallVersIn (X^10)` after every command of a legal script.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev bits innerT)
open RangeLIS.Curve.Ind RangeLIS.Curve.Little
open RangeLIS.Curve.Ind.Comp (composeMake)
open RangeLIS.BelowHalf.Piece (ShortX LegX)

/-- **Every version in the logs of a small triangle has numbers at most `M`.**  `C`: the bound of the coordinates, `k`: of the number of events; `versM C k` bounds the numbers inside of the indices of paper 2 (`cap_le`), `14 C + 47` all others. -/
def VersSt (M : ℤ) (Y : SmallSt ShortX LegX) : Prop := ∃ (n k : ℕ) (C : ℤ), (n : ℤ) ≤ C ∧ (k : ℤ) ≤ M ∧ 14 * C + 47 ≤ M ∧ versM C k ≤ M ∧ stVers n C k Y

/-- The same for a term alone, with the changes of its last event (`turned`). -/
def VersTm (M : ℤ) (x : Small ShortX LegX) : Prop := ∃ (n k : ℕ) (C : ℤ), (n : ℤ) ≤ C ∧ (k : ℤ) ≤ M ∧ 14 * C + 47 ≤ M ∧ versM C k ≤ M ∧ smallVers n C k x

/-- **The versions of all small cells in the state of a group.** -/
def SmallVersIn {T₀ : Tools} {A A' : Maker} (M : ℤ) (s : Comp.GroupSt (withSmall T₀ innerT) A A') : Prop :=
  (∀ g ∈ s.gens.toList, ∀ Y ∈ g.tri, VersSt M (Y : SmallSt ShortX LegX)) ∧ ∀ c ∈ s.cells.toList, ∀ x : Small ShortX LegX, c = Comp.smallCell (T := withSmall T₀ innerT) x → VersTm M x

variable {W : Truth} {N : Ind.Num} {B K K₂ : ℕ} {X : ℤ} {T₀ : Tools} {A A' : Maker}

theorem vers_num (hX : 512 ≤ X) {k : ℕ} (hk : (k : ℤ) ≤ 540 * X ^ 4) : (k : ℤ) ≤ X ^ 10 ∧ 14 * X + 47 ≤ X ^ 10 ∧ versM X k ≤ X ^ 10 := by
  have p4 : 1 ≤ X ^ 4 := one_le_pow₀ (by omega)
  have p7 : 0 ≤ X ^ 7 := by positivity
  have a : (X + 2) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (by omega) (by omega) 3
  have b : (512 : ℤ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have e : X ^ 10 = X ^ 7 * X ^ 3 := by ring
  have f : X ^ 7 * 512 ^ 3 ≤ X ^ 10 := e ▸ mul_le_mul_of_nonneg_left b p7
  have g : X ^ 4 ≤ X ^ 7 := pow_le_pow_right₀ (by omega) (by omega)
  have h : X ≤ X ^ 7 := le_self_pow₀ (by omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have m : (X + 2) ^ 3 * ((k : ℤ) + 1) ≤ (2 * X) ^ 3 * (541 * X ^ 4) := mul_le_mul a (by omega) (by positivity) (by positivity)
  have m' : (2 * X) ^ 3 * (541 * X ^ 4) = 4328 * X ^ 7 := by ring
  have m'' : versM X k = 17920 * ((X + 2) ^ 3 * ((k : ℤ) + 1)) := by unfold versM; ring
  omega

/-- **The versions of the small cells of a group, after every command.** -/
theorem state_vers {r : Script (composeMake (withSmall T₀ innerT) B N A A')} {Y : Spec (composeMake (withSmall T₀ innerT) B N A A')} {S κ₀ b : ℕ} (hW : W.Ok b) (hr : r.Right Y W S κ₀)
    (hF : Comp.Fresh (withSmall T₀ innerT) A A' W r.I N r.now K) (hL : Comp.Logs (withSmall T₀ innerT) W r.I N r.now r.Z (Comp.mkOf W r) K K₂) (hS : 256 * bits W.n ^ 6 ≤ N.S) (hX : (12 * W.n : ℤ) + r.I.loc W r.now + 2 ≤ X) (h5 : 512 ≤ X)
    (hf : Sized X (fixN ⟨N, W.seed, bits W.n, r.I⟩)) : ∀ k ≤ r.cs.length, ∀ s : Comp.GroupSt (withSmall T₀ innerT) A A', s = r.play W.seed k → SmallVersIn (X ^ 10) s :=
  group_each innerT hW hr hF hL fun P D u m evs shut hm hu hD hP hs _ hl => by
    obtain ⟨hq, hZ, -, len, ts, -⟩ := entry_plot hW hr.place hr.span.1 hS hm (by omega) hf hu hD hP hs
    obtain ⟨a, b⟩ := small_vers_in hq hZ len (by omega) evs shut
    have k4 : ((evs.length * termsAt (Comp.plotOf ⟨N, W.seed, bits W.n, r.I⟩ P D) : ℕ) : ℤ) ≤ 540 * X ^ 4 := by
      push_cast
      calc (evs.length : ℤ) * (termsAt (Comp.plotOf ⟨N, W.seed, bits W.n, r.I⟩ P D) : ℤ) ≤ X * (540 * X ^ 3) := mul_le_mul (by omega) ts (by positivity) (by omega)
        _ = 540 * X ^ 4 := by ring
    obtain ⟨n1, n2, n3⟩ := vers_num h5 k4
    exact ⟨⟨_, _, X, hq.1.1, n1, n2, n3, a⟩, fun y hy => ⟨_, _, X, hq.1.1, n1, n2, n3, b y hy⟩⟩

end RangeLIS.Curve.Size
