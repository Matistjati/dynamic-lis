import RangeLIS.Curve.KSizeHighAdopt
import RangeLIS.Curve.PCellHitOk
import RangeLIS.Curve.KGrabDates
import RangeLIS.Curve.GCall
import RangeLIS.Curve.ETopPush

/-!
# The size of the stored numbers, high cells 6: how large the changes of a passage are

**Paper:** `sec:formal`, "The size of the numbers".

A score of the file is between `0` and `n` (`kept_small`); so each run of a passage has a value between `-n` and `n`, and a list of runs has at most `n + 1` pieces (`pass_small`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.PaperText.Below (bits ch_le_card btw)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (lg)
open RangeLIS.PaperText.Below.Whole (card_grid)

variable {A : Maker} {F : Flank A} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D K : ℕ} {T : ℕ → ℕ} {N : Ind.Num}

theorem file_few (hW : W.Ok B) (I : Ind.Place) (t : ℕ) : (I.file W t).card ≤ W.n := by
  have f : (RangeLIS.PaperText.Below.ptsAt W.X W.n W.P W.es false t).card ≤ W.n :=
    card_grid (RangeLIS.Curve.Ind.Logs.file_one (I := ⟨false, 0, 0, 0, 0, 0⟩) hW t) (Top.grid_at hW t)
  rcases h : I.g with _ | _
  · unfold Ind.Place.file; rw [h]; exact f
  · unfold Ind.Place.file; rw [h]
    have := file_turn (W := W) false t
    rw [Bool.not_false] at this
    rw [this]
    exact Finset.card_image_le.trans f

/-- **A score is at most `n`.** -/
theorem kept_small (hW : W.Ok B) (t : ℕ) (c i x : ℤ) : 0 ≤ F.kept W t c i x ∧ F.kept W t c i x ≤ W.n := by
  unfold Flank.kept Low.scores
  refine ⟨by positivity, ?_⟩
  have a := ch_le_card (P := F.J.file W t) (F.at_ i) (c, x)
  have b : (btw (F.J.file W t) (F.at_ i) (c, x)).card ≤ (F.J.file W t).card := Finset.card_le_card (Finset.filter_subset _ _)
  have := file_few hW F.J t
  exact_mod_cast a.trans (b.trans this)

/-- The last adoption. -/
theorem since_last (g : F.Good Z W p k κ₀ B fan T D) : (F.sinceT D).val = T F.log.size := by
  obtain ⟨m, w, c, a, -⟩ := g.since g.place.2.1 (le_refl D)
  have h1 := w.le
  have h2 := mt (g.dates.2 (m + 1)).2 (by omega)
  rw [a, show m = F.log.size by omega]

/-- **The runs of one passage since the last adoption.** -/
theorem pass_small (g : F.Good Z W p k κ₀ B fan T D) (hW : W.Ok B) (hn : W.n = p.n) (H : Ind.Holds B p N k κ₀ K A Z) {b : ℕ} (hb : b = bits W.n) {i : ℤ} (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) (hw : (F.way i).roles = F.net.route i) :
    ∀ L ∈ (F.passT b (F.sinceT D).val D i).val, L.length ≤ W.n + 1 ∧ ∀ r ∈ L, |r.2.2| ≤ W.n := by
  subst hb
  obtain ⟨scr, hT⟩ := g.team hW hn H
  have big := Tall.two_bits W.n
  have lab := g.place.1.labels
  have l := g.labels i hi.1 hi.2
  have hb : F.J.e - F.J.d < 2 ^ bits W.n ∧ bits W.n ≤ lg (2 ^ bits W.n) + 1 := by
    refine ⟨?_, ?_⟩
    · have : ((8 * W.n + 8 : ℕ) : ℤ) < ((2 ^ bits W.n : ℕ) : ℤ) := by exact_mod_cast big
      push_cast at this; omega
    · have : bits W.n ≤ Nat.log 2 (2 ^ bits W.n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact (this.trans (Nat.le_succ _)).trans (Nat.le_succ _)
  have t : F.Within T D F.log.size D := ⟨le_rfl, (g.dates.2 _).2 le_rfl, le_rfl, fun h => absurd h (Nat.not_succ_le_self _)⟩
  obtain ⟨a1, a2, -⟩ := Flank.pass_spec g hW hT t hb hi hw
  rw [since_last g]
  intro L hL
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
  obtain ⟨⟨r1, -⟩, -⟩ := a2 j (by rw [← a1]; exact hj)
  have e : (F.passT (bits W.n) (T F.log.size) D i).val.getD j [] = (F.passT (bits W.n) (T F.log.size) D i).val[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [e] at r1
  refine ⟨?_, fun r hr => ?_⟩
  · have := RangeLIS.Curve.One.splits_short (by omega) r1; omega
  · rw [(splits_in r1 r hr).2.2]
    have x := kept_small (F := F) hW D (((F.at_ i).1 :: (F.net.route i).map Net.Role.y).getD j 0) i r.1
    have y := kept_small (F := F) hW (T F.log.size) (((F.at_ i).1 :: (F.net.route i).map Net.Role.y).getD j 0) i r.1
    rw [abs_le]; omega

/-- The heights of the same runs. -/
theorem pass_places (g : F.Good Z W p k κ₀ B fan T D) (hW : W.Ok B) (hn : W.n = p.n) (H : Ind.Holds B p N k κ₀ K A Z) {b : ℕ} (hb : b = bits W.n) {i : ℤ} (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) (hw : (F.way i).roles = F.net.route i) :
    ∀ L ∈ (F.passT b (F.sinceT D).val D i).val, ∀ r ∈ L, |r.1| ≤ W.n := by
  subst hb
  obtain ⟨scr, hT⟩ := g.team hW hn H
  have big := Tall.two_bits W.n
  have lab := g.place.1.labels
  have l := g.labels i hi.1 hi.2
  have hb : F.J.e - F.J.d < 2 ^ bits W.n ∧ bits W.n ≤ lg (2 ^ bits W.n) + 1 := by
    refine ⟨?_, ?_⟩
    · have : ((8 * W.n + 8 : ℕ) : ℤ) < ((2 ^ bits W.n : ℕ) : ℤ) := by exact_mod_cast big
      push_cast at this; omega
    · have : bits W.n ≤ Nat.log 2 (2 ^ bits W.n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact (this.trans (Nat.le_succ _)).trans (Nat.le_succ _)
  have t : F.Within T D F.log.size D := ⟨le_rfl, (g.dates.2 _).2 le_rfl, le_rfl, fun h => absurd h (Nat.not_succ_le_self _)⟩
  obtain ⟨a1, a2, -⟩ := Flank.pass_spec g hW hT t hb hi hw
  rw [since_last g]
  intro L hL
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
  obtain ⟨⟨r1, -⟩, -⟩ := a2 j (by rw [← a1]; exact hj)
  have e : (F.passT (bits W.n) (T F.log.size) D i).val.getD j [] = (F.passT (bits W.n) (T F.log.size) D i).val[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [e] at r1
  intro r hr
  have := (splits_in r1 r hr).1
  rw [abs_le]; omega

end RangeLIS.Curve.Size.High
