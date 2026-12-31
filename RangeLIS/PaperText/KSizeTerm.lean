import RangeLIS.PaperText.KTermOps
import RangeLIS.PaperText.JWords

/-!
# The size of the numbers in the small piece of the text: one input in one term

`TermVerT.After C₀ c₀ k`: all live maxima of the input in the term have had at most `k` changes, and their numbers are bounded by this.  `makeTerm_sizeT`, `weightTerm_sizeT`, `repair_sizeT`: the start and one change.
What the installation must bound (`BirthSmall`, `Small`, `cap`) is about the structures for all inputs and is from the library.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open DynLIS.CubeBlock.K3 (mid)
open RangeLIS.Steps RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Dual (first_near)

variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {W M₀ X : ℤ} {k : ℕ}

variable {t : Term} {B : Birth σs σl} {L : LayerSt} {j : ℕ}

/-! ### Terms -/

/-- All live maxima of the term have had at most `k` events. -/
def TermVerT.After (C₀ c₀ : ℤ) (k : ℕ) : TermVerT → Prop
  | .short C => C.After C₀ c₀ k
  | .high Cs => ∀ (j : ℕ) C, Cs.getD j none = some C → C.1.After C₀ c₀ k ∧ C.2.After C₀ c₀ k

theorem TermVerT.After.mono {C₀ c₀ : ℤ} {k' : ℕ} (hk : k ≤ k') : ∀ {N : TermVerT}, N.After C₀ c₀ k → N.After C₀ c₀ k'
  | .short _, h => CellT.After.mono h hk
  | .high _, h => fun j C e => ⟨(h j C e).1.mono hk, (h j C e).2.mono hk⟩

section

variable (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hB : BirthSmall K q B M₀ X) (ht : t.Near X)

include hI hB ht

theorem makeTerm_sizeT {i c : ℤ} (hc : |c| ≤ W) : ∀ N, (makeTermT K q I t B i c).val = some N → N.After (cap W M₀ X) W 0 := by
  intro N hN
  unfold makeTermT at hN
  split at hN
  · simp only [val_bind, val_pure, Option.map_eq_some_iff] at hN
    obtain ⟨C, h1, rfl⟩ := hN
    exact cellT_size hc C h1
  · simp only [val_bind, val_pure, Option.some.injEq] at hN
    subst hN
    intro j C e
    have e := each_some e
    unfold makeLayerT at e
    split at e
    · simp at e
    · simp only [val_bind] at e
      split at e
      · rename_i h1 h2
        simp only [val_pure, Option.some.injEq] at e
        subst e
        exact ⟨cellT_size hc _ h1, cellT_size hc _ h2⟩
      · simp at e

theorem weightTerm_sizeT (G : TermGeo σs σl) {N : TermVerT} (hN : N.After (cap W M₀ X) W k) (up : Bool) (c d : ℤ) :
    (weightTermT K q I t B G N up c d).val.After (cap W M₀ X) W (k + 1) := by
  unfold weightTermT
  split
  · exact CellT.weightT_size (ctxS_small hI hB ht _) ht.2.2 hN _ _ _ _
  · rename_i Ls Cs hL
    intro j C e
    have e := each_some e
    unfold weightLayerT at e
    split at e
    · rename_i L D h1 h2
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := layers hI hB ht hL h1
      exact ⟨CellT.weightT_size a1 a2 (hN j _ h2).1 _ _ _ _, CellT.weightT_size b1 b2 (hN j _ h2).2 _ _ _ _⟩
    · simp at e
  · exact hN.mono (Nat.le_succ k)

theorem repair_sizeT (G G' : TermGeo σs σl) {N : TermVerT} (hN : N.After (cap W M₀ X) W k) (up : Bool) (D : TermEdit) :
    (repairT K q I t B G G' N up D).val.1.After (cap W M₀ X) W (k + 1) := by
  unfold repairT
  split
  · exact CellT.matrixT_size (ctxS_small hI hB ht _) ht.2.2 hN _ _ _ _
  · rename_i Ls Cs Ds hL
    intro j C e
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add] at e
    have e := range_some e
    simp only [Function.comp_apply] at e
    unfold editLayerT at e
    split at e
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := layers hI hB ht hL h1
      exact ⟨CellT.matrixT_size a1 a2 (hN j _ h2).1 _ _ _ _, CellT.weightT_size b1 b2 (hN j _ h2).2 _ _ _ _⟩
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      obtain ⟨-, b1, b2⟩ := layers hI hB ht hL h1
      exact ⟨(hN j _ h2).1.mono (Nat.le_succ k), CellT.matrixT_size b1 b2 (hN j _ h2).2 _ _ _ _⟩
    · simp only [val_bind, val_pure] at e
      exact ⟨(hN j _ e).1.mono (Nat.le_succ k), (hN j _ e).2.mono (Nat.le_succ k)⟩
  · exact hN.mono (Nat.le_succ k)

end

end RangeLIS.PaperText.Below
