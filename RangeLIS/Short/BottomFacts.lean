import RangeLIS.Short.BottomDefs
import RangeLIS.Short.LeafLife
import RangeLIS.Short.KindBase
import RangeLIS.Short.LegRectsMain
import RangeLIS.Curve.LTextScreens

/-!
# Bottom units, part 2: points, legs, rectangles

**Paper (short proof):** `sec:sizes`, `lem:static-index` (b), `lem:steep` (a).

`putT_spec`, `dropT_spec`: the counted changes of the list.  `pts_fit`: the points of a place are fit for `lem:static-index`.  `steep_gap`: below the height of a source old and present extended legs are equal, so their difference is that of the legs extended by `0`.  `legs_path`: `k` events are `k` patches.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Steps
open WaveLIS (score Sorted)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Short.LegRects (legRectsT legRead leg Proper)

variable {b : ℕ} {W : Truth} {I : Place} {u D : ℕ} {src : List PaperText.Below.Pt} {i₀ : ℤ}

theorem putT_spec (c : PaperText.Below.Pt) : ∀ l, (putT c l).val = Clock.putPt c l ∧ (putT c l).cost ≤ l.length + 1
  | [] => ⟨rfl, by simp [putT]⟩
  | c' :: l => by
    have ih := putT_spec c l
    unfold putT Clock.putPt
    split_ifs <;> simp [ih.1]
    have := ih.2; omega

theorem dropT_spec (c : PaperText.Below.Pt) : ∀ l, (dropT c l).val = l.erase c ∧ (dropT c l).cost ≤ l.length + 1
  | [] => ⟨rfl, by simp [dropT]⟩
  | c' :: l => by
    have ih := dropT_spec c l
    unfold dropT
    rw [List.erase_cons]
    by_cases h : c' = c
    · simp [h]
    · simp [h, ih.1]
      have := ih.2; omega

theorem editT_spec (v : PaperText.Below.Ev) (Z : List PaperText.Below.Pt) : (editT v Z).val = Clock.onePt Z v ∧ (editT v Z).cost ≤ Z.length + 1 := by
  unfold editT Clock.onePt; split_ifs
  · exact putT_spec _ _
  · exact dropT_spec _ _

/-- What a parent gives, in the words of `lem:static-index`. -/
theorem pts_fit (hW : W.Ok b) (I : Place) (D : ℕ) : Pts (ptsOf W I D) I.a I.b I.d I.e := by
  obtain ⟨h1, h2⟩ := pts_fine (I := I) (u := D) hW
  refine ⟨h1, h2, fun c hc => ?_⟩
  have := Clock.mem_pts.1 hc
  unfold Place.pop at this
  exact (Finset.mem_filter.1 this).2

/-- The sources of a right life. -/
def Srcs (I : Place) (src : List PaperText.Below.Pt) : Prop :=
  (∀ v ∈ src, (I.a ≤ v.1 ∧ v.1 ≤ I.b) ∧ I.d ≤ v.2 ∧ v.2 ≤ I.e) ∧ src.Pairwise fun v v' => v.2 < v'.2 ∧ v'.1 ≤ v.1

theorem Srcs.fit (h : Srcs I src) : LegRects.Sources src I.a I.b I.d I.e := ⟨h.1, h.2.imp fun l => ⟨l.2, l.1⟩⟩

theorem Srcs.inside (h : Srcs I src) {i : ℤ} (h0 : i₀ ≤ i) (h1 : i ≤ i₀ + src.length - 1) : (I.a ≤ (source' src i₀ i).1 ∧ (source' src i₀ i).1 ≤ I.b) ∧ I.d ≤ (source' src i₀ i).2 ∧ (source' src i₀ i).2 ≤ I.e :=
  h.1 _ (pivot_mem (ps := src) (p := i - i₀) ⟨by omega, by omega⟩)

theorem Srcs.marks (h : Srcs I src) (i₀ : ℤ) : Marks I.a I.b i₀ (i₀ + src.length - 1) (source' src i₀) := by
  refine ⟨fun i h0 h1 => (h.inside h0 h1).1, fun i j ri rj hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | l
  · exact ⟨le_rfl, le_rfl⟩
  · have := LegRects.src_lt h.fit (p := i - i₀) (q := j - i₀) (by obtain ⟨h, -⟩ := ri; omega) (by omega) (by obtain ⟨-, h⟩ := rj; omega)
    exact ⟨this.1, this.2.le⟩

/-- **The difference of extended legs is the difference of the legs extended by zero.** -/
theorem steep_gap (i z : ℤ) : legsAt W I src i₀ D i z - legsAt W I src i₀ u i z = leg (ptsOf W I D) I.b src i₀ i z - leg (ptsOf W I u) I.b src i₀ i z := by
  have e : pivot src (i - i₀) = source' src i₀ i := rfl
  unfold legsAt legSecond leg
  rw [e]
  split_ifs <;> ring

/-- **`k` events of the place change the legs by `k` patches.** -/
theorem legs_path (hW : W.Ok b) (hI : I.Ok W) (hs : Srcs I src) (h : u ≤ D) : Path (legShape I src i₀) (I.own W u D).length (legsAt W I src i₀ u) (legsAt W I src i₀ D) :=
  (steep_a_path (Ω := Om W.n) (dates_own hW h) (by have := (Om_big W.n).2; omega) 0 0 I.d I.e hI.slab.2.1 (hs.marks i₀)).2.2.1

/-! ### Rectangles -/

theorem rectSum_append (A B : List Rect) (i z : ℤ) : rectSum (A ++ B) i z = rectSum A i z + rectSum B i z := by unfold rectSum; rw [List.map_append, List.sum_append]

theorem rectSum_neg (A : List Rect) (i z : ℤ) : rectSum (A.map fun x : Rect => (x.1, -x.2)) i z = -rectSum A i z := by
  unfold rectSum
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

end RangeLIS.Short.Bottom
