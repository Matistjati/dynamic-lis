import RangeLIS.Curve.WECurve

/-!
# The text in Lean, §16: one step of the induction

**Paper:** `lem:high-step`, `lem:low-step`, `lem:setup`.

* **`lem_high_step`**, **`lem_low_step`**, **`lem_setup`**: lem:high-step, lem:low-step, lem:setup of the longer text, for the programs `theTools B` of the step.

| text | here |
|---|---|
| "the groups fulfil the contract with the factor `K`" | `Kids … K` |
| a group in a true history that is used rightly | `Setting` |
| "with a factor `≲ K^κ₁`" | every `K' ≥ (2 log n)^κ₁ · K^κ₁`, in `Big` |
| (i), (ii) for the layers, for the low rectangles | `HighGoal`, `LowGoal`: tests, lists and captures (`TermsAre`), the costs (`Dues`) and the prices of the table |
| (iii); (iv) | the desks of `Serves`; `Paid` and the prices of new inputs |

`Big` also has the conditions (sizes) and `n < F^B`; `B` is the constant `κ₀` of lem:sources.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Comp
open RangeLIS.PaperText.Below (bits)

variable (B : ℕ)

/-- The senses of the step. -/
noncomputable abbrev theSense : Sense (theStep B) := sense (theTools B) B

theorem small_done : SmallOk B (theTools B).small :=
  Little.quick_text.elim fun _ h => h.elim fun _ h => h.elim fun _ hK => Little.small_ok hK B

theorem lives_done : LivesPart B (theTools B) := lives_part (Logs.log_ok B) (Logs.cut_ok B) (small_done B)

theorem frame_done : FramePart B (theStep B) (theSense B) :=
  frame_part (logs_part (Logs.log_ok B) (Logs.cut_ok B) (small_done B)) (Logs.log_ok B) (Logs.cut_ok B) (small_done B) (Tall.highOk B) (Low.lowOk B)

/-- A part with the frame as its only fact needs the children alone. -/
theorem from_kids {goal : Goal (theStep B)}
    (h : FromKids B (theStep B) (theSense B) (fun N K _ _ Z Z' W r => Frame (theSense B) N K Z Z' W r) goal) :
    FromKids B (theStep B) (theSense B) (fun _ _ _ _ _ _ _ _ => True) goal := by
  obtain ⟨b₁, h1⟩ := frame_done B
  obtain ⟨b₂, h2⟩ := h
  refine ⟨b₁ + 1 + b₂ + (b₁ + 1) * b₂, fun p st κ₀ K K₁ K' A A' Z Z' W r hB hK kids hs _ => ?_⟩
  obtain ⟨K₂, l, B1, B2⟩ := hB.two le_rfl
  exact h2 p st κ₀ K K₂ K' A A' Z Z' W r B2 (hK.trans l) kids hs (h1 p st κ₀ K K₁ K₂ A A' Z Z' W r B1 hK kids hs trivial)

/-- **lem:high-step.** "Let the groups of a layer on level `j` fulfil the contract on level `j+1` with the factor `K`. Adopt the legs after every `H(ρ)` events. Then (i) and (ii) hold for the layer with a factor `≲ K^κ₁`, where `κ₁` is a constant." -/
theorem lem_high_step : ∃ κ₁ : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script ((theStep B).make st.N A A')),
    Big B κ₁ p st κ₀ K K' → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((theSense B).of st.N Z Z') W r → HighGoal (theSense B) st.N K' Z Z' W r := by
  obtain ⟨b, h⟩ := from_kids B (high_from B (theTools B) (lives_done B) (Tall.highOk B))
  exact ⟨b, fun p st κ₀ K K' A A' Z Z' W r hB hk hs => h p st κ₀ K K K' A A' Z Z' W r hB le_rfl hk hs trivial⟩

/-- **lem:low-step.** "Let the groups of a low rectangle on level `j` fulfil the contract on level `j` with the factor `K`. Open after every `D_j(ρ)` events. Then (i) and (ii) hold for the low rectangle with a factor `≲ K^κ₁`." -/
theorem lem_low_step : ∃ κ₁ : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script ((theStep B).make st.N A A')),
    Big B κ₁ p st κ₀ K K' → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((theSense B).of st.N Z Z') W r → LowGoal (theSense B) st.N K' Z Z' W r := by
  obtain ⟨b, h⟩ := from_kids B (low_from B (theTools B) (lives_done B) (Low.lowOk B))
  exact ⟨b, fun p st κ₀ K K' A A' Z Z' W r hB hk hs => h p st κ₀ K K K' A A' Z Z' W r hB le_rfl hk hs trivial⟩

/-- **lem:setup.** "Under the assumptions of lem:high-step and lem:low-step for all regions of a group on level `j`, parts (iii) and (iv) hold for this group with a factor `≲ K^κ₁`." -/
theorem lem_setup : ∃ κ₁ : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script ((theStep B).make st.N A A')),
    Big B κ₁ p st κ₀ K K' → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((theSense B).of st.N Z Z') W r →
    let M := ((theSense B).of st.N Z Z').of W r
    (∀ k D, r.Upto k D → ∀ π π', r.Period k D π π' → ∀ t, π ≤ t → t ≤ π' → ∀ R j m, Ind.Fits R j W r.I r.φ π t m →
      (((theStep B).make st.N A A').desk (r.Q k) (r.play W.seed k) π t).Good R (M.note t) j K' K' m (r.I.own W π t).length (K' * (M.load W r.I π + M.load W r.I t))) ∧
    (∃ a, Paid st.N K' W r M a) := by
  obtain ⟨b, -, h⟩ := step (the_parts (Quest.lent_layer_is (B := B)))
  refine ⟨b, fun p st κ₀ K K' A A' Z Z' W r hB hk hs => ?_⟩
  have c := h p st κ₀ K K' A A' Z Z' (one_le_bits p.n) hB hk W hs.truth.1 hs.truth.2 r hs.right hs.rank
  exact ⟨fun k D hu => (c.serves k D hu).desk, c.paid⟩

end RangeLIS.Curve.Text
