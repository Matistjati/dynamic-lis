module

public import RangeLIS.CubeBlock.GridSplit

/-!
# Useful cuts, and `mat` as a score

* `bot` and `top` are the lowest and the highest cut.
* `middle P Q v` follows the line at the position `v` inside the strip from `P` to `Q`; it is `P` for `v = 0` and `Q` for `v = X`.
* `mat_ext`, `mat_score`: an entry is a score of the whole grid. `mat_monge`: the Monge property of `mat`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K1

open WaveLIS DirectLIS CubeOuter

variable {X Y : ℤ} {C P Q : ℤ → ℤ} {Z : Grid}

/-- The lowest cut: west, then up. -/
def bot (s : ℤ) : ℤ := max 0 (-s)

/-- The highest cut: up, then west. -/
def top (X Y s : ℤ) : ℤ := min X (Y - s)

theorem isCut_bot (hX : 0 ≤ X) (hY : 0 ≤ Y) : IsCut X Y bot := by
  refine ⟨?_, ?_, fun s _ _ => ?_⟩ <;> unfold bot <;> omega

theorem isCut_top (hX : 0 ≤ X) (hY : 0 ≤ Y) : IsCut X Y (top X Y) := by
  refine ⟨?_, ?_, fun s _ _ => ?_⟩ <;> unfold top <;> omega

theorem under_bot (h : IsCut X Y C) : Under X Y bot C := fun s hs => by have := IsCut.box h hs; unfold bot; omega

theorem under_top (h : IsCut X Y C) : Under X Y C (top X Y) := fun s hs => by have := IsCut.box h hs; unfold top; omega

/-- From `P` along the line at the position `v` to `Q`, or the other way round. -/
def middle (P Q : ℤ → ℤ) (v s : ℤ) : ℤ := max (P s) (min (Q s) v)

theorem isCut_middle (hP : IsCut X Y P) (hQ : IsCut X Y Q) (v : ℤ) : IsCut X Y (middle P Q v) := by
  refine ⟨?_, ?_, fun s a b => ?_⟩ <;> unfold middle
  · rw [hP.first, hQ.first]; omega
  · rw [hP.last, hQ.last]; omega
  · have := hP.step s a b
    have := hQ.step s a b
    omega

theorem middle_mono (P Q : ℤ → ℤ) {l r : ℤ} (lr : l ≤ r) : Under X Y (middle P Q l) (middle P Q r) := fun _ _ => by unfold middle; omega

theorem middle_first (hP : IsCut X Y P) {s : ℤ} (hs : IsV X Y s) : middle P Q 0 s = P s := by have := IsCut.box hP hs; unfold middle; omega

theorem middle_last (hQ : IsCut X Y Q) (h : Under X Y P Q) {s : ℤ} (hs : IsV X Y s) : middle P Q X s = Q s := by
  have := IsCut.box hQ hs
  have := h s hs
  unfold middle
  omega

/-! ### Entries of `mat` -/

/-- An entry is a continued score of the whole grid. -/
theorem mat_ext (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    mat P Q Z s t = ext Z (vertex P s) (vertex Q t) := by
  rw [mat, ext_eq, ext_eq]
  unfold wext
  rw [strip_score hZ hP hQ hs ht]

theorem mat_score (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t)
    (h : vertex P s ≤ vertex Q t) : mat P Q Z s t = score Z (vertex P s) (vertex Q t) := by
  rw [mat_ext hZ hP hQ hs ht, ext, ite_eq_left h]

/-- The Monge property of continued scores, for any four points of which the two pairs are antitone. -/
theorem ext_monge (hZ : Sorted Z) {p u q v : Point} (hs : NW p u) (ht : NW q v) : ext Z p v + ext Z u q ≤ ext Z p q + ext Z u v := by
  simp only [ext_eq]
  exact wext_monge hZ wt_id (inside_univ _) hs ht

theorem mat_monge (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) {s s' t t' : ℤ} (hs : IsV X Y s) (hs' : IsV X Y s') (ss : s ≤ s')
    (ht : IsV X Y t) (ht' : IsV X Y t') (tt : t ≤ t') : mat P Q Z s t' + mat P Q Z s' t ≤ mat P Q Z s t + mat P Q Z s' t' :=
  ext_monge (InGrid.between hZ P Q).sorted (IsCut.nw hP hs hs' ss) (IsCut.nw hQ ht ht' tt)

end DynLIS.CubeBlock.K1
