import RangeLIS.PaperText.PSize
import RangeLIS.PaperText.PGood
import RangeLIS.PaperText.ISizeLeg
import RangeLIS.PaperText.IText
import RangeLIS.PaperText.TLeafOps

/-!
# The sizes of all numbers of one layer, the legs and the selector

One layer `RowQ` of a rectangle of a small piece (`TLeafOps.lean`), with the legs of `lem_general_b_text` (`innerT`) and the selector `pickT`.

* **`rowWords B x`**: all numbers in it are between `-B` and `B`: the present legs, and the selector with the legs of its last build.
* **`RowKept H n k Y b x`**: after `k` events; `H` bounds the coordinates of the slab as in the library's `SizeInside.lean` (`span H n = 2H+2+n`, at most `2H+1` points), `Y` is the bound of `PSize.lean`.  `row_new_kept`, `row_edit_kept`, `RowKept.words`.

Any points, any events, right or wrong, on every tape.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade

open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point)
open RangeLIS.BelowHalf.Piece (Spot LegX span)
open DynLIS.CubeBlock (Nums.face Nums.LegS Nums.pt)
open DynLIS.CubeBlock.K9 (Leg Room Face cap grown grown_mono)

/-- **All numbers of one layer.** -/
def rowWords (B : ℤ) : RowQ LegX (Pick.State LegX) → Prop
  | ⟨leg, pick⟩ => Nums.face B B leg ∧ Pick.words B (Nums.face B B) pick

/-- The legs of a layer after at most `k` events. -/
abbrev LegKept (H n k : ℕ) (s : LegX) : Prop := Leg (span H n) (2 * H + 1) k s

/-- **One layer after at most `k` events.** -/
structure RowKept (H n k : ℕ) (Y : ℤ) (b : PickBox) (x : RowQ LegX (Pick.State LegX)) : Prop where
  leg : LegKept H n k x.leg
  pick : Pick.Kept Y b (LegKept H n k) x.pick

variable {H n k D : ℕ} {Y B : ℤ} {q : Spot} {b : PickBox} {x : RowQ LegX (Pick.State LegX)}

theorem RowKept.mono {k' : ℕ} (hk : k ≤ k') (h : RowKept H n k Y b x) : RowKept H n k' Y b x := ⟨h.leg.mono hk, h.pick.mono fun _ h => h.mono hk⟩

/-- **The layer is built**, for the pivots `ps` and the points of the term `e`. -/
theorem row_new_kept (hr : Room (span H q.n) q.n q.x₀ q.x₁) {e : Entry} (hb : Pick.BoxIn Y (boxQ q e.term D)) (j : ℕ) {ps : List Point} (hZ : ∀ z ∈ e.pts, Nums.pt (span H q.n) z) (hp : ∀ p ∈ ps, Nums.pt (span H q.n) p)
    (lZ : e.pts.length ≤ 2 * H + 1) (lp : ps.length ≤ 2 * H + 1) (hl : (ps.length : ℤ) ≤ Y) (hy : ∀ p ∈ ps, |p.2| ≤ Y) : RowKept H q.n 0 Y (boxQ q e.term D) (rowNew innerT pickT q e j D ps).val := by
  have leg : LegKept H q.n 0 ((innerT.legs q).build (Piece.winOf e.term j) e.pts ps).val := leg_newT q.T hr (Piece.winOf e.term j) hZ hp lZ lp
  simp only [rowNew, val_bind, val_pure]
  exact ⟨leg, Pick.kept_build hb _ hl hy leg⟩

/-- **An event**, at any point. -/
theorem row_edit_kept (hb : Pick.BoxIn Y b) (h : RowKept H q.n k Y b x) (z : Point) (up : Bool) : RowKept H q.n (k + 1) Y b (rowEdit innerT pickT q b z up x).val := by
  have leg : LegKept H q.n (k + 1) ((innerT.legs q).event x.leg z up).val.2.1 := (leg_changeT (T := q.T) (n := q.n) (l := q.x₀) (r := q.x₁) h.leg z up).2
  simp only [rowEdit, val_bind, val_pure]
  exact ⟨leg, Pick.kept_event hb _ (h.pick.mono fun _ h => h.mono (Nat.le_succ k)) leg _⟩

/-- **Every number of the layer is at most `B`**; the two bounds of the legs are those of the library (`Words.Deep`). -/
theorem RowKept.words {k' : ℕ} (hb : Pick.BoxIn Y b) (h : RowKept H n k Y b x) (hk : k ≤ k') (d : Words.Deep H n k' B) (hB : 2 * Y + 3 ≤ B) : rowWords B x := by
  have up : ∀ s, LegKept H n k s → Nums.face B B s := fun s h => DynLIS.CubeBlock.Nums.face_mono d.1 ((grown_mono hk).trans d.2) h.nums
  obtain ⟨leg, pick⟩ := x
  exact ⟨up _ h.leg, h.pick.words hb up hB⟩

end RangeLIS.PaperText.Below.Trade
