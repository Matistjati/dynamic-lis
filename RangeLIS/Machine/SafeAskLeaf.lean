import RangeLIS.Machine.SafeAskScreen

/-!
# Word-size conditions of a query (8): a leaf

`leaf_safe`: the three steps of the level of a leaf are safe under their contracts, and its screening. The new numbers: the difference of two answers of kernels (`leafDiff`, at most `n`), and the
row of a midpoint, which lies in `0, …, n` (`laneRow`: its right end is at most `z1` of the box).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ} {b : Leaf} {v : Alg.View} {rev : Bool}

theorem liveD_ok (h : LeafIs n b v) (rev : Bool) : KerOK n (liveD b rev) := by
  rw [h.2.2 rev]
  exact (kerBuild_ok _).mono (h.1.lengths rev).2

theorem leafDiff_small (h : LeafIs n b v) (rev : Bool) (x z : ℕ) : |(leafDiff b rev x z).val| ≤ (n : ℤ) := by
  have h1 := kerAt_range (liveD_ok h rev) x z
  have h2 := kerAt_range (frame_kerOK h.1 rev) x z
  simp only [leafDiff, val_bind, val_pure]
  rw [abs_le]; constructor <;> omega

theorem leafDiff_safe (hB : Ample σ n c) (h : LeafIs n b v) (rev : Bool) (x z : ℕ) : leafDiff.Safe σ b rev x z := by
  have hn := hB.num
  refine ⟨kerAt_safe (liveD_ok h rev) (by omega) _ _, kerAt_safe (frame_kerOK h.1 rev) (by omega) _ _, ?_⟩
  rintro _ rfl _ rfl
  have := leafDiff_small h rev x z
  simp only [leafDiff, val_bind, val_pure] at this
  exact hB.int (this.trans (by omega))

theorem leafBox_safe (hB : Ample σ n c) (h : LeafIs n b v) (rev : Bool) (q : Box) : leafBox.Safe σ b rev q := ⟨leafDiff_safe hB h rev _ _, fun _ => leafDiff_safe hB h rev _ _⟩

theorem leafMid_safe (hB : Ample σ n c) (h : LeafIs n b v) {m : Mid} (hJ : Words.weighted n n m.ask.job) (hx : m.ask.x ≤ n) : leafMid.Safe σ n b rev m := by
  have hn := hB.num
  have e : (laneRow n true (laneStart n m)).2 ≤ n := (min_le_right _ _).trans hJ.1.1.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact hB.nat (by omega)
  · rintro _ rfl; exact hB.nat (by omega)
  · rintro _ rfl; exact monoRuns_safe (by omega) fun _ _ => leafDiff_safe hB h rev _ _
  · rintro _ rfl _ rfl
    exact choose_safe (frame_selGood h.1 rev) hB hJ hx (monoRuns_small (leafDiff_small h rev _) _ _ _ (by omega))

/-- **A leaf is safe.** -/
theorem leaf_safe (hB : Ample σ n c) : LvlSafe n c (LeafIs n) (lvlLeaf n) (fun b rev ms => leafSweep.Safe σ n b rev ms) (fun b rev a => leafOld.Safe σ b rev a)
    (fun b rev ps => leafCerts.Safe σ b rev ps) := by
  refine ⟨fun b v hb rev ms h1 h2 _ => ?_, fun b v hb rev a h1 h2 _ => ?_, fun b v hb rev ps _ _ _ => ?_⟩
  · refine traverseL_safe σ fun m hm => ?_
    obtain ⟨w1, w2⟩ := ask_small' (h1.1 m hm).1 (h2 m hm)
    exact leafMid_safe hB hb w1 w2
  · exact top_safe (frame_selGood hb.1 rev) hB (ask_small' h1 h2).1 _
  · exact traverseL_safe σ fun p _ => leafBox_safe hB hb rev _

theorem leafScreen_safe (hB : Ample σ n c) : ScreenSafe n c (LeafIs n) leafScreen (fun b rev qs => leafScreen.Safe σ b rev qs) := by
  intro b v hb rev qs _ _ _
  exact ⟨fun _ => mapL_safe σ fun _ _ => trivial, fun _ => traverseL_safe σ fun q _ => leafBox_safe hB hb rev q⟩

end RangeLIS.Machine
