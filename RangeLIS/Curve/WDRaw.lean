import RangeLIS.Curve.WCFits

/-!
# The raw scores of a group between two dates

**Paper:** `lem:group-points`, `lem:frozen`, `lem:group-line`.

* `Place.pairs_rising`: increasing differences on all pairs `d ≤ x ≤ j ≤ e`, at every date.
* `Place.raw_near`: one signed unit mask for each event of the group; events elsewhere change nothing on these pairs.
* `Place.score_unit`: a start one label higher loses at most one.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open RangeLIS.BelowHalf.Meet (Rising)
open RangeLIS.PaperText.Below (pl mem_pl pl_sorted ch_eq_score)

variable {B : ℕ} {W : Truth} {I : Place}

theorem Place.pairs_rising (hW : W.Ok B) (hI : I.Ok W) (t : ℕ) : Rising (One.pairs I.d I.e) (I.score W t) := Low.slab_rising (file_one hW I t) hI.slab.2.1 I.d (I.e + 1)

theorem Place.raw_near (hW : W.Ok B) (hI : I.Ok W) {u t : ℕ} (h : u ≤ t) : Low.Near (One.pairs I.d I.e) (I.own W u t).length (I.score W u) (I.score W t) := by
  obtain ⟨h1, h2, h3⟩ := PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g h
  have := Low.slab_near hI.slab.2.1 I.d I.e _ h1 h2
  rw [← h3, List.countP_eq_length_filter] at this
  exact this

theorem Place.score_unit (hW : W.Ok B) (t : ℕ) (x j : ℤ) : I.score W t x j ≤ I.score W t (x + 1) j + 1 := by
  have ho := file_one hW I t
  have hn := heights_differ ho (pl_sorted ho.slotInj) fun c hc => mem_pl.1 hc
  have key : ∀ y, I.score W t y j = WaveLIS.score (pl (I.file W t)) (I.a, y) (I.b, j) := fun y => ch_eq_score ho.slotInj _ _
  rw [key, key]
  have := down_near (pl_sorted ho.slotInj) hn I.a (by omega : x ≤ x + 1) (I.b, j)
  omega

end RangeLIS.Curve.Ind
