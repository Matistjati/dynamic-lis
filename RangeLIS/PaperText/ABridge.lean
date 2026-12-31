import RangeLIS.PaperText.ADefsRows
import RangeLIS.PaperText.ADefsCert
import RangeLIS.Corridor.Transfer
import RangeLIS.Corridor.TransferJoin
import RangeLIS.Corridor.CertStmts
import RangeLIS.Corridor.EditsGain

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The definitions of the text and those of the library `RangeLIS.Corridor` are the same

`transfer w x z` is `Corridor.T w x z`, a path of the text is a path of the library with the same value, and so on.
With this, theorems of the library give the lemmas of the text. No lemma of the text is in this file.
-/

namespace RangeLIS.PaperText

/-- The transfer of the text is the transfer `T` of the library. -/
theorem transfer_eq_T (w : List ℕ) (x z : ℕ) : (transfer w x z : ℤ) = Corridor.T w x z := by
  apply le_antisymm
  · obtain ⟨s, hs, hl⟩ := exists_incSub w x z
    rw [← hl]
    exact Corridor.le_T ⟨hs.sub, hs.inc, hs.win⟩
  · obtain ⟨c, hc, hl⟩ := Corridor.exists_T w x z
    rw [← hl]
    exact_mod_cast IncSub.length_le ⟨hc.1, hc.2.1, hc.2.2⟩

theorem isPath_iff {k : ℕ} {p : ℕ → ℕ} {x z : ℕ} : IsPath k p x z ↔ Corridor.IsPath k p x z :=
  ⟨fun h => ⟨h.start, h.stop, h.mono⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The transfers of the words `w_1, w_2, …`, counted from 0 as in the library. -/
noncomputable abbrev trs (W : ℕ → List ℕ) : ℕ → ℕ → ℕ → ℤ := fun t => Corridor.T (W (t + 1))

theorem pathVal_eq (W : ℕ → List ℕ) (k : ℕ) (p : ℕ → ℕ) : pathVal W k p = Corridor.pathVal (trs W) k p :=
  Finset.sum_congr rfl fun t _ => transfer_eq_T _ _ _

theorem trs_isTransfer (W : ℕ → List ℕ) (t : ℕ) : Corridor.IsTransfer (trs W t) := Corridor.isTransfer_T _

/-- The transfer of `w_1 ⋯ w_k` is the composition of those of the words. -/
theorem joins_concatW (W : ℕ → List ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Corridor.Joins (trs W) k (Corridor.T (concatW W k)) := by
  have hne : (List.range k).map (fun t => W (t + 1)) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this; omega
  have h := Corridor.joinsStmt _ hne
  rw [List.length_map, List.length_range] at h
  refine h.congr (fun t ht x z => ?_) fun x z _ => ?_
  · simp [trs, ht]
  · rw [concatW, List.flatMap_def]

theorem isOptPath_iff {W : ℕ → List ℕ} {k x z : ℕ} {p : ℕ → ℕ} :
    IsOptPath W k x z p ↔ Corridor.IsOpt (trs W) k (Corridor.T (concatW W k)) p x z := by
  rw [IsOptPath, Corridor.IsOpt, isPath_iff, pathVal_eq, transfer_eq_T]

/-- The box of the library with the given ends. Only `z₀` and `z₁` matter for a gain. -/
abbrev bx (x₀ x₁ z₀ z₁ : ℕ) : Corridor.Box := ⟨x₀, x₁, z₀, z₁⟩

theorem gain_eq (w : List ℕ) {z₀ z₁ x : ℕ} (ω : ℕ → ℤ) (x₀ x₁ : ℕ) (hz : z₀ ≤ z₁) (hx : x ≤ z₁) :
    gain w z₀ z₁ ω x = Corridor.gain (Corridor.T w) ω (bx x₀ x₁ z₀ z₁) x := by
  have h := gain_isGreatest (w := w) (ω := ω) hz hx
  apply le_antisymm
  · obtain ⟨z, h1, h2, h3⟩ := h.1
    rw [← h3, transfer_eq_T]
    exact Corridor.le_opt (fun z => Corridor.T w x z + ω z) (max_le h2 h1.1) h1.2
  · obtain ⟨z, h1, h2, h3⟩ := Corridor.exists_eq_opt (fun z => Corridor.T w x z + ω z) (max_le hx hz)
    refine le_of_eq_of_le h3.symm (h.2 ⟨z, ⟨(le_max_right _ _).trans h1, h2⟩, (le_max_left _ _).trans h1, ?_⟩)
    rw [transfer_eq_T]

/-- A best path for a start in the case "Weights" is one in the library. -/
theorem optW_iff {W : ℕ → List ℕ} {k z₀ z₁ : ℕ} (hk : 1 ≤ k) {ω : ℕ → ℤ} {x : ℕ} {p : ℕ → ℕ} (x₀ x₁ : ℕ)
    (hz : z₀ ≤ z₁) (hx : x ≤ z₁) :
    OptW W k z₀ z₁ ω x p ↔
      Corridor.IsOptW (trs W) k (Corridor.T (concatW W k)) ω (bx x₀ x₁ z₀ z₁) p x := by
  have hJ := joins_concatW W hk
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine Corridor.Cert.optW_of_ge hJ (isPath_iff.1 h1) h2 h3 ?_
    obtain ⟨r, hr⟩ := Corridor.Cert.exists_optW (b := bx x₀ x₁ z₀ z₁) hJ ω (x := x) (max_le hx hz)
    rw [← Corridor.Cert.optW_val hr, ← pathVal_eq, ← pathVal_eq]
    exact h4 r (isPath_iff.2 hr.1.1) ((le_max_right _ _).trans hr.2.1) hr.2.2.1
  · intro h
    refine ⟨⟨isPath_iff.2 h.1.1, (le_max_right _ _).trans h.2.1, h.2.2.1⟩, fun π h1 h2 h3 => ?_⟩
    rw [pathVal_eq, pathVal_eq, Corridor.Cert.optW_val h]
    exact Corridor.Cert.val_le_gain hJ (isPath_iff.1 h1) h2 h3

theorem edits_iff {d : ℕ} {w w' : List ℕ} (h : Edits d w w') : Corridor.Edits d w w' ∧ IsWord w' := by
  induction h with
  | refl w hw => exact ⟨.refl w hw.nodup, hw⟩
  | insert _ hw ih => exact ⟨.step ih.1 (.ins _ _ _ hw.nodup), hw⟩
  | @delete d w w₁ w₂ h _ ih =>
    refine ⟨.step ih.1 (.del _ _ _ ih.2.nodup), ?_, fun a ha => ih.2.pos a ?_⟩
    · exact ih.2.nodup.sublist ((List.Sublist.refl w₁).append (List.sublist_cons_self h w₂))
    · rcases List.mem_append.1 ha with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)

/-- A box of the text as a box of the library. -/
def Box.toLib (B : Box) : Corridor.Box := ⟨B.x₀, B.x₁, B.z₀, B.z₁⟩

theorem Box.toLib_good (B : Box) : B.toLib.Good := ⟨B.hx, B.hz, B.h₀, B.h₁⟩

theorem Box.const_iff (B : Box) (f : ℕ → ℕ → ℤ) : B.Const f ↔ ∃ c, Corridor.Const f B.toLib c := by
  constructor
  · intro h
    exact ⟨f B.x₀ B.z₀, fun x z h1 h2 h3 h4 h5 =>
      h x z B.x₀ B.z₀ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ ⟨⟨le_rfl, B.hx⟩, ⟨le_rfl, B.hz⟩, B.h₀⟩⟩
  · rintro ⟨c, h⟩ x z x' z' h1 h2
    rw [h x z h1.1.1 h1.1.2 h1.2.1.1 h1.2.1.2 h1.2.2, h x' z' h2.1.1 h2.1.2 h2.2.1.1 h2.2.1.2 h2.2.2]

/-- In an ordered list every box is before every later one. -/
theorem OrderedBoxes.pairwise {l : List Box} (h : OrderedBoxes l) :
    (l.map Box.toLib).Pairwise Corridor.Box.Before := by
  rw [List.pairwise_map]
  let R : Box → Box → Prop := fun B B' => B.toLib.Before B'.toLib
  have : Trans R R R := ⟨fun {a b c} h1 h2 => ⟨h1.1.trans (b.hx.trans h2.1), h1.2.trans (b.hz.trans h2.2)⟩⟩
  have h' : l.IsChain R := h
  have h2 : l.Pairwise R := List.isChain_iff_pairwise.1 h'
  exact h2

end RangeLIS.PaperText
