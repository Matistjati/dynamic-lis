import RangeLIS.Curve.CState

/-!
# From one cell to its group: the claims for a term depend only on the programs for this term

**Paper:** `lem:high-step`, `lem:low-step`.

`HighAlike`, `FlatAlike`: two kits have the same programs for the term `C` (the captured data may have another type).
* `HighTerm.alike`, `FlatTerm.alike`, `Renews.alike`: then the claims go over.
* `kit_high`, `kit_low`: the kit of the group is like the kit of the one cell that it has under the name of `C`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

/-- The same programs for the high cell `C`. -/
structure HighAlike (T T' : TermKit) (C : Term) : Prop where
  num : T'.ext = T.ext ∧ T'.steep = T.steep
  stand : T'.stand C = T.stand C
  stay : T'.stay C = T.stay C
  mark : T'.mark C = T.mark C
  pts : T'.pts C = T.pts C
  turned : T'.turned C = T.turned C
  grab : ∀ t, (T'.grab C t).cost = (T.grab C t).cost ∧ ∀ γ, T'.leg (T'.grab C t).val γ = T.leg (T.grab C t).val γ

/-- The same programs for the other term `C`. -/
structure FlatAlike (T T' : TermKit) (C : Term) : Prop where
  across : T'.across C = T.across C
  values : T'.values C = T.values C
  pts : T'.pts C = T.pts C
  last : T'.last C = T.last C
  kept : T'.kept C = T.kept C
  grab : ∀ t, (T'.grab C t).cost = (T.grab C t).cost ∧ T'.mat (T'.grab C t).val = T.mat (T.grab C t).val

variable {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {T₁ T₂ : TermKit} {D E : ℕ} {g : Gen} {C : Term}

theorem HighTerm.alike (h : HighAlike T₁ T₂ C) (H : HighTerm N K W I M (depthOf T₁ I E) T₁ D g C) : HighTerm N K W I M (depthOf T₂ I E) T₂ D g C := by
  have eA : (depthOf T₂ I E).A C = (depthOf T₁ I E).A C := by unfold depthOf; simp only [h.pts, h.mark, h.num.1]
  have eC : (depthOf T₂ I E).C C = (depthOf T₁ I E).C C := by unfold depthOf; simp only [h.pts, h.mark, h.num.1]
  have eh : (depthOf T₂ I E).ht C = (depthOf T₁ I E).ht C := by unfold depthOf; simp only [h.mark]
  have ea : (depthOf T₂ I E).at_ C = (depthOf T₁ I E).at_ C := rfl
  have es : (depthOf T₂ I E).steep = (depthOf T₁ I E).steep := h.num.2
  refine ⟨?_, ?_, ?_, H.apart, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.stand, eA, eC, eh, ea, es]; exact H.stand
  · rw [h.stand]; exact H.few
  · rw [h.stand]; exact H.thin
  · have := H.geo
    unfold PtsAre at this ⊢
    rw [h.stand, h.mark, h.pts, h.num.1, eA, eC, eh, es]; exact this
  · rw [h.stand, h.turned, eA, eC, ea]; exact H.turned
  · rw [h.stand, h.turned, ea]; exact H.quiet
  · rw [h.stand, h.stay, eA, eC, eh]; exact H.stay
  · intro t ht
    obtain ⟨a1, a2⟩ := H.grab t ht
    obtain ⟨b1, b2⟩ := h.grab t
    refine ⟨b1 ▸ a1, fun γ l hl => ?_⟩
    rw [h.stand] at hl
    rw [b2, eA, eC]; exact a2 γ l hl

theorem FlatTerm.alike (h : FlatAlike T₁ T₂ C) (H : FlatTerm K W I M T₁ D g C) : FlatTerm K W I M T₂ D g C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.across]; exact H.across
  · have := H.pts
    unfold PtsAre at this ⊢
    rw [h.pts]; exact this
  · rw [h.values]; exact H.values
  · intro t ht
    obtain ⟨a1, a2⟩ := H.grab t ht
    obtain ⟨b1, b2⟩ := h.grab t
    exact ⟨b1 ▸ a1, b2 ▸ a2⟩
  · rw [h.last, h.kept]; exact H.kept

theorem Renews.alike (h : FlatAlike T₁ T₂ C) (H : Renews N K W I M T₁ D g C) : Renews N K W I M T₂ D g C := by
  unfold Renews at H ⊢
  rw [h.last, h.pts]; exact H

/-! ### The kit of a group -/

variable {T : Tools} {A A' : Maker} {s : GroupSt T A A'}

/-- **The high cell `x` in its group.** -/
theorem kit_high {x : (T.high A).St} (hx : s.cells[C.name]? = some (.inl (.inr x))) {n : ℕ} (hn : s.fx.sd.n = n) (b : ℕ) :
    s.terms.high C = true ∧ HighAlike ((T.high A).kit.one x n b) s.terms C := by
  have e : s.hi C = some (.inr x) := by unfold GroupSt.hi; rw [hx]; rfl
  subst hn
  refine ⟨?_, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, fun t => ?_⟩
  · show (s.hi C).isSome = true; rw [e]; rfl
  · show ((s.hi C).map _).getD [] = _; rw [e]; rfl
  · show (fun l d => ((s.hi C).map _).getD _) = _; rw [e]; rfl
  · show (fun l d => ((s.hi C).map _).getD _) = _; rw [e]; rfl
  · show (fun t => (match s.hi C, s.fl C with
      | some x, _ => (highKit T A).pts x t
      | _, some x => (flatKit T A').pts x t
      | _, _ => return [])) = _
    rw [e]; rfl
  · show ((s.hi C).map _).getD none = _; rw [e]; rfl
  · have eg : s.terms.grab C t = (do let g ← (highKit T A).grab (.inr x) t; return some (.inl g)) := by
      show (match s.hi C, s.fl C with
        | some x, _ => (do let g ← (highKit T A).grab x t; return some (.inl g) : Steps (Option ((highKit T A).Grab ⊕ (flatKit T A').Grab)))
        | _, some x => do let g ← (flatKit T A').grab x t; return some (.inr g)
        | _, _ => return none) = _
      rw [e]
    rw [eg]
    exact ⟨rfl, fun γ => rfl⟩

/-- **The low cell `x` in its group.** -/
theorem kit_low {x : (T.low A').St} (hx : s.cells[C.name]? = some (.inr (.inr x))) {n : ℕ} (b : ℕ) :
    s.terms.high C = false ∧ FlatAlike ((T.low A').kit.one x n b) s.terms C := by
  have e : s.hi C = none := by unfold GroupSt.hi; rw [hx]; rfl
  have e' : s.fl C = some (.inr x) := by unfold GroupSt.fl; rw [hx]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun t => ?_⟩
  · show (s.hi C).isSome = false; rw [e]; rfl
  · show (fun u t => ((s.fl C).map _).getD _) = _; rw [e']; rfl
  · show (fun u t => ((s.fl C).map _).getD _) = _; rw [e']; rfl
  · show (fun t => (match s.hi C, s.fl C with
      | some x, _ => (highKit T A).pts x t
      | _, some x => (flatKit T A').pts x t
      | _, _ => return [])) = _
    rw [e, e']; rfl
  · show (fun t => ((s.fl C).map _).getD _) = _; rw [e']; rfl
  · show (fun t => ((s.fl C).map _).getD _) = _; rw [e']; rfl
  · have eg : s.terms.grab C t = (do let g ← (flatKit T A').grab (.inr x) t; return some (.inr g)) := by
      show (match s.hi C, s.fl C with
        | some x, _ => (do let g ← (highKit T A).grab x t; return some (.inl g) : Steps (Option ((highKit T A).Grab ⊕ (flatKit T A').Grab)))
        | _, some x => do let g ← (flatKit T A').grab x t; return some (.inr g)
        | _, _ => return none) = _
      rw [e, e']
    rw [eg]
    exact ⟨rfl, rfl⟩

end RangeLIS.Curve.Ind.Comp
