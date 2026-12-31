import RangeLIS.PaperText.MSizeWords
import RangeLIS.PaperText.CSmallScore
import RangeLIS.PaperText.ISizeLeg

/-!
# The numbers in the layers of the program of the text, after any events

`legsK b m k` is the invariant for the structure of (F2) in `scoresT` with at most `k` events since the build: the library's `K9.Leg b m k`, which speaks of any later events at any places. The two facts about the legs `legsT` are
`Below.leg_newT` and `Below.leg_changeT` (`ISizeLeg.lean`). Here are the two programs around it, `buildLT` and `eventLT`. What an event returns is bounded, too: the intervals `H_p` are cut to the grid by the library's `jump`.
Nothing is asked of the point of an event. For the short windows the program is that of the library, so `shortK`, `build1_kept`, `event1_kept` (`CSmallScore.lean`) stay.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Whole.Sizes

open RangeLIS.PaperText RangeLIS.PaperText.Cube.Sizes Steps
open DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

variable {b m k M Y S : ℕ}

/-- The structure of a layer after at most `k` events. -/
def legsK (b m k : ℕ) : LegsN → Prop
  | none => True
  | some s => K9.Leg b m k s

theorem legsK.mono {k' : ℕ} (hk : k ≤ k') : ∀ {s : LegsN}, legsK b m k s → legsK b m k' s
  | none, _ => trivial
  | some _, h => K9.Leg.mono hk h

/-- **Build of (F2).** -/
theorem buildLT_kept (hb : 2 * (M + Y) + 3 ≤ b) {l R : List (ℕ × ℕ)} (hl : l.length ≤ m) (hR : R.length ≤ m) (pl : ∀ p ∈ l, pair b p) (pR : ∀ p ∈ R, pair b p) (W : ℕ × ℕ) (D : ℕ) :
    legsK b m 0 (buildLT legsT S M Y l W D R).val := by
  have cast : ∀ {L : List (ℕ × ℕ)}, (∀ p ∈ L, pair b p) → ∀ z ∈ L.map cz, Nums.pt (b : ℤ) z := fun h z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := h p hp
    refine ⟨?_, ?_⟩ <;> · simp only [cz]; rw [abs_of_nonneg (Nat.cast_nonneg _)]; first | exact_mod_cast this.1 | exact_mod_cast this.2
  rcases R with _ | ⟨p, R⟩
  · trivial
  · have r : K9.Room (b : ℤ) (M + Y) 0 M := room (by omega)
    exact Below.leg_newT (m := m) S r (wz W 0) (Z := l.map cz) (ps := (p :: R).map cz) (cast pl) (cast pR) (by rw [List.length_map]; exact hl) (by rw [List.length_map]; exact hR)

/-- **An event of (F2), at any point**: the new structure, and the intervals `H_p` that it returns. -/
theorem eventLT_kept (hb : M + Y + 1 ≤ b) : ∀ {s : LegsN}, legsK b m k s → ∀ c : ℕ × ℕ, legsK b m (k + 1) (eventLT legsT S M Y s c).val.1 ∧ ∀ I ∈ (eventLT legsT S M Y s c).val.2.2, pair b I
  | none, _, c => ⟨trivial, fun I h => by simp [eventLT] at h⟩
  | some s, h, c => by
    have a := (Below.leg_changeT (T := S) (n := M + Y) (l := 0) (r := M) h (cz c) true).2
    unfold eventLT
    simp only [val_bind, val_pure, val_mapL, val_toArrayL]
    refine ⟨a, fun I hI => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hI)
    change e ∈ (K9.legEventS legsT (K9.frame (M + Y) 0 M) s (cz c)).val.2.2 at he
    simp only [K9.legEventS, val_bind, val_ite, val_pure, val_mapL] at he
    have no : ∀ {x : Option Jump}, x = none → pair b (spanB Y x) := fun h => by subst h; exact ⟨by omega, Nat.zero_le _⟩
    split_ifs at he
    · obtain ⟨J, -, rfl⟩ := List.mem_map.1 he
      exact jump_in hb J
    · exact no (bandsS_none _ _ [] (by simp) e he)

end RangeLIS.PaperText.Cube.Whole.Sizes
