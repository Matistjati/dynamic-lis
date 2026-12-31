import RangeLIS.Curve.TKitGood
import RangeLIS.Curve.QRawDefs

/-!
# The heights of the events in the raw test

**Paper:** `lem:dates`.

The test between the readings `u ≤ t` of the clock reads the heights of the events of `(u, t]` only (`gapT_congr`).  So the program can read the stored heights with the default `0` for all other numbers (`Scene.height`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

variable {ι ν : Type} {Q : Services} {y y' : ℕ → ℤ} {u t : ℕ}

theorem bind_congr' {α β : Type} (m : Steps α) {f g : α → Steps β} (h : f m.val = g m.val) : (m >>= f) = (m >>= g) := by
  show (⟨(f m.val).val, m.cost + (f m.val).cost⟩ : Steps β) = ⟨(g m.val).val, m.cost + (g m.val).cost⟩
  rw [h]

theorem bindT_congr {α β : Type} {f g : α → Steps (List β)} : ∀ {L : List α}, (∀ a ∈ L, f a = g a) → bindT f L = bindT g L
  | [], _ => rfl
  | a :: L, h => by
    unfold bindT
    rw [h a List.mem_cons_self, bindT_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The records of the log have dates in `(u, t]`. -/
theorem logT_dates (Q : Services) {a : Record} (h : a ∈ (logT Q u t).val) : u < a.2.2 ∧ a.2.2 ≤ t := by
  unfold logT at h
  rw [bindT_val, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_range'_1] at hs
  simp only [val_bind, val_traverseL, List.mem_map] at h
  obtain ⟨g, -, rfl⟩ := h
  show u < s ∧ s ≤ t
  omega

theorem touchesT_congr {E : List Record} (h : ∀ a ∈ E, y a.2.2 = y' a.2.2) : touchesT Q y u E = touchesT Q y' u E := by
  unfold touchesT
  refine bind_congr' _ ?_
  rw [bindT_congr fun a ha => ?_]
  rw [val_filterL] at ha
  rw [h a (List.mem_of_mem_filter ha)]

variable (hy : ∀ m, u < m → m ≤ t → y m = y' m)
include hy

theorem log_congr {a : Record} (h : a ∈ (logT Q u t).val) : y a.2.2 = y' a.2.2 := hy _ (logT_dates Q h).1 (logT_dates Q h).2

theorem lostT_congr (L : List Box) : lostT Q y u t L = lostT Q y' u t L := by
  unfold lostT
  refine bind_congr' _ ?_
  split_ifs
  · rfl
  · refine bind_congr' _ (bind_congr' _ (bind_congr' _ (bind_congr' _ ?_)))
    rw [touchesT_congr fun a ha => log_congr hy ha]

theorem changedT_congr : changedT Q y u t = changedT Q y' u t := by
  unfold changedT
  refine bind_congr' _ (bind_congr' _ ?_)
  rw [bindT_congr fun a ha => ?_]
  rw [val_filterL] at ha
  rw [log_congr hy (List.mem_of_mem_filter ha)]

theorem quietT_congr (d : Bool) (L : List (Case ν)) : quietT Q y u t d L = quietT Q y' u t d L := by
  unfold quietT
  refine bind_congr' _ (bind_congr' _ (bind_congr' _ ?_))
  rw [lostT_congr hy]

theorem listedT_congr (serve : Term → Steps (TermS ι)) : listedT Q serve y u t = listedT Q serve y' u t := by
  unfold listedT
  rw [changedT_congr hy]

/-- **The raw test reads the heights of the events between the two dates only.** -/
theorem gapT_congr [DecidableEq ι] (serve : Term → Steps (TermS ι)) (L : List (Case (Notes ι))) : gapT Q serve y u t L = gapT Q serve y' u t L := by
  unfold gapT
  rw [listedT_congr hy, quietT_congr hy, quietT_congr hy]

omit hy
namespace Ind

open RangeLIS.PaperText.Below (Ev)

/-- The stored heights. -/
def LogKit.heightAt (L : LogKit) (m : ℕ) : ℤ := L.ys.getD m 0

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {L : LogKit} {D now w : ℕ}

/-- The height of a real event is stored. -/
theorem Scene.height (h : Scene B N K W I M Y L T D now w) {m : ℕ} (h0 : 0 < m) (hm : m ≤ I.loc W D) : L.heightAt m = (M.G.stop (I.loc W D)).y m := by
  have e := h.log.ys m
  have e0 : (M.G.stop (I.loc W D)).y m = M.G.y m := if_pos hm
  -- a real height is above the bottom of the group
  have up : I.d < M.G.y m := by
    have hl : m - 1 < (I.own W I.D₀ now).length := by
      have := Place.loc_mono (W := W) (I := I) h.dates.1 h.dates.2
      unfold Place.loc at this hm; omega
    have a := h.shows.heights (m - 1) hl
    rw [show m - 1 + 1 = m by omega] at a
    rw [a]
    have b := List.getElem_mem hl
    unfold Place.own at b
    have c := of_decide_eq_true (List.mem_filter.1 b).2
    unfold PaperText.Below.Ev.InBox at c
    exact c.2.2.1
  rw [← e]
  unfold LogKit.heightAt
  by_cases c : m < L.ys.size
  · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem c]; rfl
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at e
    rw [Option.getD_none, e0] at e
    omega

end Ind
end RangeLIS.Curve
