import RangeLIS.Curve.DoorSizeNums
import RangeLIS.Curve.DoorSizeCells
import RangeLIS.Curve.WERoot

/-!
# The size of the stored numbers, part 17: the outermost group of the real program

**Paper:** `sec:formal`, "The size of the numbers".

**`root_sized`**: in every epoch `k` of a true history (`Truth.Ok`: legal operations and a good sample), after each of its first `j ≤ E` events, the outermost group of the program `theStep b` satisfies `GroupIn`: the numbers that `group_sized` and `group_small` name are at most `540 X⁴`, where `X` is any number with `(n+2)^9 ≤ X`, `12 n + E + 2 ≤ X` and (last date of the epoch) `≤ X`.
The hypotheses `Fresh` and `Logs` of those theorems are discharged here by `fresh_of` and `known_of`, from the contracts of the tools; the parameters by `Plan.Fits`.

**Only the outermost group**: the groups inside of its large cells are not covered (`DoorSizeCells.lean`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep smallOk fresh_of known_of bigLess)

variable {σs σl : Type}

/-- **The numbers of a group that are covered**, with the bound `M`; `now`: a bound for the dates of its logs.
* `groupN`: the fixed part, the clock, all numbers of the logs, the base of each generation (names, region, dates, first name and number of its terms), the dates of `fam` and `opens`;
* the stored small triangle of each generation (`smallStIn`) and each small term in `cells` (`smallIn`): tables, dates and lengths of their logs, tries, sites, parts, layers, terms.
**Not covered**: the large cells in `cells`, the names (`names`) of the searches, the contents of an opening, and in the small cells the versions of terms and selectors in the logs, and `turned`; numbers inside of functions. -/
def GroupIn {T₀ : Tools} {Kt : Little.Kit σs σl} {A A' : Maker} (M : ℤ) (now : ℕ) (s : Comp.GroupSt (withSmall T₀ Kt) A A') : Prop :=
  Sized M (groupN (T₀ := { T₀ with small := Little.smallTool Kt }) s) ∧ (∀ g ∈ s.gens.toList, ∀ Y ∈ g.tri, ∃ m : ℕ, (m : ℤ) ≤ M ∧ smallStIn M now m (Y : Little.SmallSt σs σl)) ∧
    ∀ c ∈ s.cells.toList, ∀ x : Little.Small σs σl, c = Comp.smallCell (T := withSmall T₀ Kt) x → ∃ m : ℕ, (m : ℤ) ≤ M ∧ smallIn M now m x

/-- `GroupIn` for the outermost group of the program, in the exponent `b`. -/
noncomputable def RootIn (P : Rates.Plan) (b n : ℕ) (M : ℤ) (now : ℕ) (s : (rootMaker (theStep b) (P.par n) Top.noMaker (P.stage n b)).State) : Prop :=
  GroupIn (T₀ := theTools b) (Kt := PaperText.Below.innerT) (A := kid (theStep b) (P.par n) Top.noMaker (P.stage n b).high) (A' := kid (theStep b) (P.par n) Top.noMaker (P.stage n b).low) M now s

/-- **The outermost group in a true history.** -/
theorem root_sized (b : ℕ) : ∃ b₁ : ℕ, ∀ (P : Rates.Plan) (W : Truth) (E k j : ℕ), P.Fits b ((2 * bits W.n) ^ b₁) W.n → W.Ok b → (∀ i, W.χ i < 2 ^ bits W.n) → (k + 1) * E ≤ W.es.length → j ≤ E →
    ∀ X : ℤ, ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X → (12 * W.n : ℤ) + E + 2 ≤ X → (((k + 1) * E : ℕ) : ℤ) ≤ X →
      RootIn P b W.n (540 * X ^ 4) ((k + 1) * E) ((rootScript (rootMaker (theStep b) (P.par W.n) Top.noMaker (P.stage W.n b)) W E k).play W.seed j) := by
  obtain ⟨b₂, h₂⟩ := fresh_of (T := theTools b) (Logs.cut_ok b) (smallOk b)
  obtain ⟨b₃, h₃⟩ := known_of (T := theTools b) (Logs.log_ok b)
  obtain ⟨b₄, h₄⟩ := Logs.nums b
  refine ⟨b₂ + b₃ + b₄ + 1, fun P W E k j hF hW hχ hk hj X x1 x2 x3 => ?_⟩
  have pn : (P.par W.n).n = W.n := by unfold Rates.Plan.par; cases P.side <;> rfl
  obtain ⟨s, qs⟩ : ∃ s, s = b₂ + b₃ + b₄ + 1 := ⟨_, rfl⟩
  rw [← qs] at hF
  obtain ⟨K, qK⟩ : ∃ K, K = (2 * bits W.n) ^ s := ⟨_, rfl⟩
  have L1 : 1 ≤ 2 * bits W.n := by have := Logs.seven_le_bits W.n; omega
  have K1 : 1 ≤ K := qK ▸ Nat.one_le_pow _ _ L1
  have big : ∀ K₁, K ≤ K₁ → Big b s (P.par W.n) (P.stage W.n b) K K₁ (K * K₁ ^ s) := fun K₁ h => by
    refine ⟨by rw [pn]; exact hF.par, by rw [pn]; exact hF.deep, by rw [pn]; exact hF.stage, by rw [pn]; exact ⟨qK.symm.le, h⟩, by rw [pn, ← qK]⟩
  have hr : (rootScript (rootMaker (theStep b) (P.par W.n) Top.noMaker (P.stage W.n b)) W E k).Right (rootSpec (Comp.sense (theTools b) b) (P.par W.n) Top.noSpec (P.stage W.n b)) W (P.par W.n).S K := root_right hW hk _
  have hF' := h₂ _ _ _ _ _ (kid (theStep b) (P.par W.n) Top.noMaker (P.stage W.n b).high) (kid (theStep b) (P.par W.n) Top.noMaker (P.stage W.n b).low) W _ _ (bigLess (big K le_rfl) (by omega)) hW pn.symm hr.place hr.span.2
  have K2 : K ≤ K * K ^ s := Nat.le_mul_of_pos_right _ (Nat.pow_pos K1)
  have hL := (h₃ _ _ _ _ _ _ _ W _ _ _ (bigLess (big (K * K ^ s) K2) (by omega)) hW pn.symm hr hF').logs
  obtain ⟨Λ, nu⟩ := h₄ _ _ _ _ _ W _ _ (bigLess (big K le_rfl) (by omega)) hW pn.symm hr.place hr.span.1 hr.span.2
  have hS : 256 * bits W.n ^ 6 ≤ (P.stage W.n b).N.S := (Nat.mul_le_mul_right _ (by norm_num)).trans nu.bins.2
  have loc : (rootPlace W (k * E)).loc W ((k + 1) * E) = E := by
    rw [Nat.succ_mul]; exact root_loc hW (by rw [← Nat.succ_mul]; exact hk)
  have le : k * E ≤ (k + 1) * E := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have hX : (12 * W.n : ℤ) + (rootPlace W (k * E)).loc W ((k + 1) * E) + 2 ≤ X := by rw [loc]; exact x2
  have hf := root_fix (D₀ := k * E) hF (Nat.one_le_pow _ _ L1) hW.pos.2 hχ x1 ((by exact_mod_cast le : ((k * E : ℕ) : ℤ) ≤ (((k + 1) * E : ℕ) : ℤ)).trans x3)
  have len := root_length (hk := hk) (rootMaker (theStep b) (P.par W.n) Top.noMaker (P.stage W.n b))
  have g1 := group_sized (T₀ := { theTools b with small := Little.smallTool PaperText.Below.innerT }) hW hr hF' hL hS hX x3 hf j (len.symm ▸ hj)
  have g2 := group_small (T₀ := theTools b) PaperText.Below.innerT hW hr hF' hL hS hX hf j (len.symm ▸ hj) _ rfl
  have X4 : (0 : ℤ) ≤ X ^ 4 := by positivity
  exact ⟨fun x hx => (g1 x hx).trans (by omega), g2.1, g2.2⟩

end RangeLIS.Curve.Size
