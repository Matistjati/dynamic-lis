import RangeLIS.Short.BottomGood
import RangeLIS.Short.LeafSide

/-!
# Bottom units, part 5: the helper

**`state_good`** (`lem:signed`, `lem:static-index` (b)): for `k` events the difference of present and saved legs has a screen with `2 k` flags and the price `≲ k`, and an exact test of one box.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Text (L pow_mono const_le six_le unit_le)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Short.LegRects (unit_square)

variable {b : ℕ}

theorem state_good : ∃ a, ∀ {W : Truth} {G : Given} {u D m : ℕ} (fin : Prop), W.Ok b → Fits W G u D m → m ≤ 4 * W.n → let e := (G.I.own W u D).length
    (stateAt W G u D).side.Good (legShape G.I G.src G.i₀) (legsAt W G.I G.src G.i₀ u) (legsAt W G.I G.src G.i₀ D) e (L (12 * W.n) ^ a) (L (12 * W.n) ^ a) (2 * e) (L (12 * W.n) ^ a * e) fin := by
  obtain ⟨a₀, h₀⟩ := read_good (b := b)
  obtain ⟨P₁, h₁⟩ := comparisonGood
  obtain ⟨P₂, h₂⟩ := rectGood
  obtain ⟨β₁, k₁⟩ := unit_square P₁
  obtain ⟨β₂, k₂⟩ := unit_square P₂
  refine ⟨a₀ + β₁ + β₂, fun {W G u D m} fin hW h hm => ?_⟩
  obtain ⟨g1, g2, g3⟩ := gap_spec hW h
  have pos := h.pos
  have path := legs_path (i₀ := G.i₀) hW h.place h.srcs h.dates
  have hc := h.place.labels.2.1
  have hn : G.I.e - G.I.d ≤ ((12 * W.n + 1 : ℕ) : ℤ) := (h.long hW).2.trans (by push_cast; omega)
  have o0 : L (12 * W.n) ^ a₀ ≤ L (12 * W.n) ^ (a₀ + β₁ + β₂) := pow_mono _ (by omega)
  have o1 : P₁.unit (12 * W.n + 1 + 4 * m) 0 ≤ L (12 * W.n) ^ (a₀ + β₁ + β₂) := (k₁ (12 * W.n) _ (by nlinarith)).trans (pow_mono _ (by omega))
  have o2 : P₂.unit (12 * W.n + 1 + (gapOf W G u D).length) 0 ≤ L (12 * W.n) ^ (a₀ + β₁ + β₂) := (k₂ (12 * W.n) _ (by nlinarith)).trans (pow_mono _ (by omega))
  refine ⟨Entry.Reads.mono (h₀ (stateAt W G u D) hW h rfl rfl rfl) o0, path.near, ?_, fun _ => Entry.Reads.mono (h₀ (stateAt W G u D) hW h rfl rfl rfl) o0, fun _ => ?_⟩
  · by_cases e : G.I.own W u D = []
    · have t : (stateAt W G u D).tests = [] := by unfold BSt.tests stateAt; simp only [if_pos e]
      have := h₁ (12 * W.n + 1) (4 * m) G.i₀ (G.i₀ + G.src.length - 1) G.I.d G.I.e [] (by omega) (h.rows hW) hc hn (fun _ q => by cases q)
      change (sumScreen (stateAt W G u D).tests).Good _ _ _ _ _
      rw [t, e]
      refine Curve.Little.good_mono this (fun i z _ => ?_) o1 (by simp [countSum]) (by simp [countSum])
      unfold legsAt; rw [pts_calm hW h.dates e]; simp [matSum]
    · have t : (stateAt W G u D).tests = [(idxOf W G u D).testT] := by unfold BSt.tests stateAt; simp only [if_neg e]
      have := h₁ (12 * W.n + 1) (4 * m) G.i₀ (G.i₀ + G.src.length - 1) G.I.d G.I.e [(gapOf W G u D, (G.I.own W u D).length)] (by omega) (h.rows hW) hc hn (fun C q => by
        rw [List.mem_singleton] at q; subst q
        exact ⟨g1, g2, path.masks.congr g3, List.length_pos_iff.2 e⟩)
      change (sumScreen (stateAt W G u D).tests).Good _ _ _ _ _
      rw [t]
      refine Curve.Little.good_mono this (fun i z f => ?_) o1 (by simp [countSum]) (by simp only [countSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; exact Nat.mul_le_mul_right _ o1)
      simp only [matSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (g3 i z f).symm
  · by_cases e : G.I.own W u D = []
    · have t : (stateAt W G u D).tests = [] := by unfold BSt.tests stateAt; simp only [if_pos e]
      change Exact ((stateAt W G u D).tests.headD _) _ _ _
      rw [t]
      have z : ∀ i z, legsAt W G.I G.src G.i₀ D i z - legsAt W G.I G.src G.i₀ u i z = 0 := fun i z => by unfold legsAt; rw [pts_calm hW h.dates e]; ring
      refine fun B hB => ⟨fun c => ?_, by simp⟩
      simp only [List.headD_nil, val_pure, Option.some.injEq, z]
      exact ⟨fun q _ _ _ => q, fun q => q B.r₁ B.c₁ ⟨⟨le_rfl, hB.1.1⟩, le_rfl, hB.1.2⟩⟩
    · have t : (stateAt W G u D).tests = [(idxOf W G u D).testT] := by unfold BSt.tests stateAt; simp only [if_neg e]
      change Exact ((stateAt W G u D).tests.headD _) _ _ _
      rw [t]
      exact Low.exact_congr (h₂ (12 * W.n + 1) G.i₀ (G.i₀ + G.src.length - 1) G.I.d G.I.e (gapOf W G u D) (by omega) (h.rows hW) hc hn g2).2.2 g3 o2

end RangeLIS.Short.Bottom
