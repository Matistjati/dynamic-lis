import RangeLIS.Machine.BelowSafeDualEdit

/-!
# One maximum fits into words (5): the two kinds of changes

* `weight_safe`: the change of the weights `v … w` by one. `matrix_safe`: the change of the matrix in a mask, restricted to the rows and arguments of this maximum (`clip_safe`). Both have the record `EventSafe`.
* `weight_hull`, `matrix_hull`: what their `hull` returns is at most `V + 1` (`HullIn`), the field `hullN` of the record.
* `dir_ends`, `dir_succ`, `dir_pred`, `clip_ends`, `clip_hull`: readings of a mask with values up to `V` over an axis of `n ≤ Y` rows (`Dir.In`), at any place.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask.Max

open RangeLIS RangeLIS.BelowHalf Steps
open BlocksSafe (Far Top far_top far_pos fit fit_abs look_safe)
open DynLIS.CubeBlock (SegMap)
open C.RangeLIS.BelowHalf C.DynLIS.CubeBlock
open RangeLIS.BelowHalf.Store (Clip Dir Mask)

variable {σ : Setting} {Y V : ℤ} {B : Dual.Base} {n : ℕ} {d0 d1 d3 d5 d7 : ℤ → Prop} {d2 d4 d6 d8 : ℤ → ℤ → Prop}

/-! ### Readings of a mask -/

theorem look_near (i : ℤ) : ∀ (t : DynLIS.CubeBlock.K3.Seg) (a b : ℤ), Store.Seg.In V t → |(DynLIS.CubeBlock.K3.look i t a b).val| ≤ V
  | .leaf v, _, _, h => by simp only [DynLIS.CubeBlock.K3.look, val_bind, val_pure]; exact h
  | .node l r, a, b, h => by
    simp only [DynLIS.CubeBlock.K3.look, val_bind, val_ite]
    split_ifs
    · exact look_near i l _ _ h.1
    · exact look_near i r _ _ h.2

theorem map_near {m : SegMap} (h : Store.Map.In n V m) (i : ℤ) : |(m.get i).val| ≤ V := look_near i _ _ _ h.1

theorem map_safe (R : Space σ Y V) (hn : (n : ℤ) ≤ Y) {m : SegMap} (h : Store.Map.In n V m) (i : ℤ) : SegMap.get.Safe σ m i := by
  have r := room R
  have w := DynLIS.CubeBlock.K3.wide_spec n
  have w' := (DynLIS.CubeBlock.K3.wide_aux n).2.2.1
  have e : |m.w| ≤ 2 * Y := by rw [h.2.2, abs_of_nonneg (by omega)]; omega
  exact look_safe (B := 2 * Y) (by omega) i m.t (by rwa [abs_neg]) e

section Directory

variable {D : Dir} (R : Space σ Y V) (hn : (n : ℤ) ≤ Y) (hD : D.In n V)
include R hn hD

theorem dir_ends (z : ℤ) : Store.Dir.ends.Safe σ D z := ⟨map_safe R hn hD.1 z, map_safe R hn hD.2.1 _⟩

theorem dir_succ (z : ℤ) : Store.Dir.succ.Safe σ D z := map_safe R hn hD.2.2.2 _

theorem dir_pred (z : ℤ) : Store.Dir.pred.Safe σ D z := by
  refine ⟨map_safe R hn hD.2.2.1 z, ?_⟩
  rintro _ rfl
  have := map_near hD.2.2.1 z; have r := room R
  exact fit_v R (by rw [abs_le] at *; omega)

theorem clip_make {p q : ℤ} (hp : |p| ≤ Y) (hq : |q| ≤ Y) (c d : ℤ) : Store.Clip.make.Safe σ D p q c d := both_safe (room R).2.2.1 hp hq (fun z _ => dir_ends R hn hD z) fun z _ => dir_ends R hn hD z

theorem clip_ends {K : Clip} (hd : |K.d| ≤ Y) (z : ℤ) : Store.Clip.ends.Safe σ K D z := by
  have : σ.fits (K.d + 1) = true := fit_v R (by have := room R; rw [abs_le] at *; omega)
  exact ⟨dir_ends R hn hD z, this, this⟩

theorem clip_hull (K : Clip) (l : ℤ) {h : ℤ} (hh : |h| ≤ Y + 2) : Store.Clip.hull.Safe σ K D l h :=
  ⟨fun _ => dir_succ R hn hD _, fun _ => dir_pred R hn hD _, fun _ => fit_v R (by have := room R; rw [abs_le] at *; omega)⟩

omit hn in
theorem ends_size {K : Clip} (hc : |K.c| ≤ Y) (hd : |K.d| ≤ Y) (z : ℤ) : |(K.ends D z).val.1| ≤ V ∧ |(K.ends D z).val.2| ≤ V := by
  have r := room R
  have a := map_near hD.1 z; have b := map_near hD.2.1 (-z)
  simp only [Clip.ends, Dir.ends, val_bind, val_pure]
  constructor <;> (rw [abs_le] at *; omega)

omit hn in
theorem hull_size (K : Clip) {l h : ℤ} (hl : |l| ≤ Y + 2) (hh : |h| ≤ Y + 2) : |(K.hull D l h).val.1| ≤ V + 1 ∧ |(K.hull D l h).val.2| ≤ V + 1 := by
  have r := room R
  have a := map_near hD.2.2.2 (-(max l K.s)); have b := map_near hD.2.2.1 (min h K.e)
  simp only [Clip.hull, Dir.succ, Dir.pred, val_ite, val_bind, val_pure]
  split_ifs with c
  · constructor <;> (rw [abs_le] at *; dsimp only; omega)
  · constructor <;> (rw [abs_le] at *; dsimp only; omega)

end Directory

/-! ### Weights -/

variable (R : Space σ Y V) (hB : BaseIn Y B)
include R hB

theorem weight_hull (up : Bool) (v w : ℤ) : HullIn Y V (Dual.Event.weight B up v w) := fun _ _ _ _ => by
  have r := room R; have b := hB.lo
  simp only [Dual.Event.weight, val_pure]
  constructor <;> (rw [abs_le] at *; omega)

/-- **The change of the weights `v … w`.** -/
theorem weight_safe (up : Bool) {v w : ℤ} (hv : |v| + 2 ≤ V) (hw : |w| + 2 ≤ V) :
    EventSafe Y V (Dual.Event.weight B up v w) (fun _ => σ.fits (B.x1 + 1) = true ∧ σ.fits (B.x1 + 1) = true) (fun _ => σ.fits (w + 1) = true) (fun _ _ => True → σ.fits (B.lo + 1) = true) := by
  have r := room R
  have a := hB.x1; have b := hB.lo
  have fx : |B.x1 + 1| ≤ V := by rw [abs_le] at *; omega
  have fl : |B.lo + 1| ≤ V := by rw [abs_le] at *; omega
  have fw : |w + 1| ≤ V := by have := abs_add_le w 1; rw [abs_one] at this; omega
  refine ⟨fun _ _ => ⟨fit_v R (by omega), fit_v R (by omega)⟩, fun _ => fit_v R (by omega), fun _ _ _ _ _ => fit_v R (by omega), fun _ => ⟨fx, fx⟩, fun _ => fw, ?_, weight_hull R hB up v w⟩
  rintro _ ⟨⟩
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-! ### A mask -/

variable {D : Mask} (hn : (n : ℤ) ≤ Y) (hD : D.In n V)
include hn hD

theorem clip_safe : Dual.Event.clip.Safe σ B D d0 d1 d2 d3 d4 d5 d6 d7 d8 := ⟨clip_make R hn hD.1 hB.lo hB.hi _ _, clip_make R hn hD.2 hB.x0 hB.x1 _ _⟩

omit hB hn in
theorem matrix_hull (up : Bool) (r c : Clip) : HullIn Y V (Dual.Event.matrix up D r c) := fun _ _ hl hh => hull_size R hD.1 r hl hh

/-- **The change of the matrix in a mask.** -/
theorem matrix_safe (up : Bool) : let c := (Dual.Event.clip B D).val
    EventSafe Y V (Dual.Event.matrix up D c.1 c.2) (fun x => Store.Clip.ends.Safe σ c.1 D.rows x) (fun x => Store.Clip.ends.Safe σ c.2 D.cols x) (fun x y => True → Store.Clip.hull.Safe σ c.1 D.rows x y) :=
  ⟨fun z _ => clip_ends R hn hD.1 hB.x1 z, fun x => clip_ends R hn hD.2 hB.hi x, fun l _ _ hh _ => clip_hull R hn hD.1 _ l hh, fun z => ends_size R hD.1 hB.x0 hB.x1 z, fun x => (ends_size R hD.2 hB.lo hB.hi x).2, fun _ e => (by cases e), matrix_hull R hD up _ _⟩

end RangeLIS.Machine.Below.Ask.Max
