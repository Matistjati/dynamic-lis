import RangeLIS.PaperText.KSizeSites

/-!
# The size of the interval that a small piece returns

**`shift_closeT`**: at most `H + 1` after a change of the input, whatever the version is.  **`apply_closeT`**: at most `cap W M₀ X + 5 k + 3` after a ticket, for a version with at most `k` changes.  Both are found by searches of the piece itself, so their size does
not grow from piece to piece.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Dual (first_near last_near)

/-! ### Terms -/

variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {W M₀ X : ℤ} {k : ℕ}

theorem repair_closeT {t : Term} {B : Birth σs σl} (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hB : BirthSmall K q B M₀ X) (ht : t.Near X) (G G' : TermGeo σs σl) {N : TermVerT}
    (hN : N.After (cap W M₀ X) W k) (hs : N.Sites X) (up : Bool) (D : TermEdit) : Close (cap W M₀ X + 5 * k + 2) (repairT K q I t B G G' N up D).val.2 := by
  have one := cap_pos (k := k) hI ((abs_nonneg _).trans (hB.short 0 0)) ht.1
  unfold repairT
  split
  · simp only [val_bind, val_pure]
    exact CellT.matrixT_close (ctxS_small hI hB ht _) ht.2.2 hN hs _ _ _ _
  · rename_i Ls Cs Ds hL
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add]
    refine most_close one fun J hJ => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hJ
    simp only [Function.comp_apply]
    unfold editLayerT
    split
    · rename_i L C₀ D h1 h2 h3
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := layers hI hB ht hL h1
      simp only [val_bind, val_pure]
      exact CellT.weightT_close b1 b2 (hN j _ h2).2 (hs j _ h2).2 _ _ _ _
    · rename_i L C₀ D h1 h2 h3
      obtain ⟨-, b1, b2⟩ := layers hI hB ht hL h1
      simp only [val_bind, val_pure]
      exact CellT.matrixT_close b1 b2 (hN j _ h2).2 (hs j _ h2).2 _ _ _ _
    · exact close_none one
  · exact close_none one

/-! ### Names -/

variable {v : NameT} {g : Geo σs σl}

/-- **An edit of the input** returns an interval next to the piece. -/
theorem shift_closeT {H : ℤ} (h1 : |v.lo| ≤ H) (h2 : |q.b| ≤ H) (up : Bool) (c d : ℤ) : Close (H + 1) (shiftT K q I s g v up c d).val.2 := by
  have h0 := (abs_nonneg _).trans h1
  by_cases h : c ≤ d
  · simp only [shiftT, h, ite_true, val_bind, val_pure, gains, both]
    have key : ∀ p p' : ℤ → Steps Bool, Close (H + 1) ((DynLIS.CubeBlock.K3.first v.lo q.b p).val, (DynLIS.CubeBlock.K3.last v.lo q.b p').val) := fun p p' => by
      have a := first_near p v.lo q.b; have b := last_near p' v.lo q.b
      simp only [Close, abs_le] at *; omega
    exact key _ _
  · simp only [shiftT, h, ite_false, val_pure]; exact close_none (by omega)

theorem repairAll_closeT (hS : Small K q I s W M₀ X) (hS' : Near X s) (hv : v.After W M₀ X k) (hs : v.Sites X) (t : Ticket σs σl) : ∀ (xs : List (Entry × TermEdit)),
    (∀ x ∈ xs, x.1.term.Near X ∧ x.1.term.In X) → ∀ (T : Table TermVerT), ∀ y ∈ (repairAllT K q I s t v xs T).val.2, Close (cap W M₀ X + 5 * k + 2) y.2
  | [], _, T, y, h => by simp [repairAllT] at h
  | x :: xs, he, T, y, h => by
    have ih := fun T => repairAll_closeT hS hS' hv hs t xs (fun x h => he x (List.mem_cons_of_mem _ h)) T
    simp only [repairAllT, val_bind] at h
    split at h
    · rename_i V G' h1 h2
      obtain ⟨e1, e2⟩ := he x List.mem_cons_self
      obtain ⟨h3, h4⟩ := termOf_sizeT hS e1 hv V h1
      simp only [val_bind, val_pure, List.mem_cons] at h
      rcases h with rfl | h
      · exact repair_closeT hS.wt h4 e1 _ _ h3 (termOf_sitesT hS' e2 hs V h1) _ _
      · exact ih _ y h
    · exact ih _ y h

theorem unite_closeT {b : ℤ} (hb : 0 ≤ b) : ∀ (l : List (Entry × (ℤ × ℤ))), (∀ y ∈ l, Close b y.2) → Close (b + 1) (uniteT K q I s g v l).val
  | [], _ => close_none (by omega)
  | x :: xs, h => by
    have ih := unite_closeT hb xs fun y h' => h y (List.mem_cons_of_mem _ h')
    obtain ⟨x1, x2⟩ := h x List.mem_cons_self
    simp only [uniteT, val_bind]
    split
    · exact ih
    · rename_i m hm
      have r := seekS_range _ _ _ _ _ le_rfl m hm
      simp only [val_bind, val_pure, around]
      have key : ∀ p : ℤ → Steps Bool, Close (b + 1) ((DynLIS.CubeBlock.K3.first x.2.1 m p).val, (DynLIS.CubeBlock.K3.last m x.2.2 p).val) := fun p => by
        have a := first_near p x.2.1 m; have b := last_near p m x.2.2
        simp only [Close, abs_le] at *; omega
      split_ifs
      · exact ⟨abs_min_le_max_abs_abs.trans (max_le ih.1 (key _).1), abs_max_le_max_abs_abs.trans (max_le ih.2 (key _).2)⟩
      · exact key _

/-- **A ticket** for a input after `k` events, whatever its masks are. -/
theorem apply_closeT (hS : Small K q I s W M₀ X) (hS' : Near X s) (hM : 0 ≤ M₀) (hv : v.After W M₀ X k) (hs : v.Sites X) (t : Ticket σs σl)
    (ht : ∀ x ∈ t.ts, x.1.term.Near X ∧ x.1.term.In X) : Close (cap W M₀ X + 5 * k + 3) (ticketT K q I s t v).val.2 := by
  have one := cap_pos (k := k) hS.wt hM hS'.pos
  have r := repairAll_closeT hS hS' hv hs t _ ht v.t
  simp only [ticketT, val_bind, val_ite, val_pure]
  have e : cap W M₀ X + 5 * k + 3 = cap W M₀ X + 5 * k + 2 + 1 := by ring
  rw [e]
  split_ifs <;> exact unite_closeT (by omega) _ r

end RangeLIS.PaperText.Below
