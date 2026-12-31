import RangeLIS.PaperText.QLeafSize
import RangeLIS.PaperText.PSizeRow
import RangeLIS.PaperText.TLeafText

/-!
# The sizes of the numbers in the leaves `leafText`

**`leafText_sized`**: `leafText = leafQ innerT pickT` (`TLeafText.lean`) with the list for a layer (`rowWords`, `PSizeRow.lean`): all numbers in the state are at most `(n+2)^37`, on every tape, for every given `S`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (ShortI LegI)
open RangeLIS.PaperText.Below (pickT)

/-- A layer after at most `k` events, in a box with the coordinates of a term. -/
def RowAll (H : ℕ) (q : BelowHalf.Piece.Spot) (b : PickBox) (k : ℕ) (x : RowQ LegI (Pick.State LegI)) : Prop := Pick.BoxIn (2 * H + 2) b ∧ RowKept H q.n k (2 * H + 2) b x

theorem row_all (H : ℕ) : RowSized pickT H (RowAll H) ∧ RowWords H (RowAll H) rowWords := by
  refine ⟨⟨fun {q e} k {D ps} hq he hD sub hl _ => ?_, fun z up h _ _ => ⟨h.1, row_edit_kept h.1 h.2 z up⟩, fun hk h => ⟨h.1, h.2.mono hk⟩⟩, fun q b k E x B hq h hk r => ?_⟩
  · obtain ⟨t1, t2, t3, t4⟩ := he.term
    obtain ⟨n1, n2⟩ := hq.n
    have box : Pick.BoxIn (2 * (H : ℤ) + 2) (boxQ q e.term D) := ⟨t1.trans (by omega), t2.trans (by omega), t3.trans (by omega), t4.trans (by omega), by change (D : ℤ) ≤ _; omega, n1, by change 2 * (q.n : ℤ) + 1 ≤ _; omega⟩
    have pt : ∀ z ∈ e.pts, DynLIS.CubeBlock.Nums.pt (BelowHalf.Piece.span H q.n) z := fun z hz => by
      obtain ⟨a, b⟩ := he.pts z hz
      exact ⟨a.trans (by unfold BelowHalf.Piece.span; omega), b.trans (by unfold BelowHalf.Piece.span; omega)⟩
    exact ⟨box, row_new_kept hq.room box k pt (fun p hp => pt p (sub p hp)) he.few hl (by omega) fun p hp => (he.pts p (sub p hp)).2.trans (by omega)⟩
  · have := r.linear
    exact h.2.words h.1 hk r.deep (by omega)

/-- **All numbers in a leaf are at most `(n+2)^37`.** -/
theorem leafText_sized : TermSized leafText (leafN rowWords) .leaf 37 := leaf_sized fun H => ⟨_, row_all H⟩

end RangeLIS.PaperText.Below.Trade
