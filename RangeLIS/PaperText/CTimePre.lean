import RangeLIS.PaperText.CTimeCube

/-! # Time, 32: preprocessing, one point

"If the points of a block are added to the set of tails in the order of their positions, a point with the key `y` makes `y` a tail, and the next larger tail, if there is one, disappears."
`tails_add` proves this, and `addT` does it for the points of a block. The proof uses the blocks of one position: `fo 1 {(1,y)} f` is the profile after the point. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Y : ℕ} {f g : ℕ → ℕ}

theorem fo_none (hf : IsProf Y f) {M z : ℕ} (hz : z ≤ Y) : fo M ∅ f z = f z := by
  apply le_antisymm
  · refine fo_le fun x hx => ?_
    have h1 := T_le_card (M := M) (P0 := ∅) hx
    rw [filter_empty, card_empty] at h1
    have h2 := hf.mono hx hz
    push_cast at h1; omega
  · have := le_fo (M := M) (P := ∅) (f := f) (le_refl z); rw [T_self] at this; omega

/-- One point with the key `y`: `max(f(z), f(y-1)+1)` for `z ≥ y`. -/
theorem fo_one (hf : IsProf Y f) {y z : ℕ} (h1 : 1 ≤ y) (hz : z ≤ Y) : fo 1 {(1, y)} f z = ((if y ≤ z then max (f z) (f (y-1) + 1) else f z : ℕ) : ℤ) := by
  rw [Nat.cast_ite]
  have a1 : (f z : ℤ) ≤ fo 1 {(1, y)} f z := by have := le_fo (M := 1) (P := {(1, y)}) (f := f) (le_refl z); rw [T_self] at this; omega
  have a2 : ∀ x ≤ z, (T 1 {(1, y)} x z : ℤ) ≤ if x < y ∧ y ≤ z then 1 else 0 := fun x hx => by
    refine (T_le_card hx).trans ?_
    rw [filter_singleton]; split_ifs <;> simp
  split_ifs with h
  · apply le_antisymm
    · refine fo_le fun x hx => ?_
      have h2 := a2 x hx
      by_cases h3 : x < y
      · have := hf.mono (show x ≤ y - 1 by omega) (by omega)
        rw [ite_eq_left ⟨h3, h⟩] at h2; push_cast; omega
      · have := hf.mono hx hz
        rw [ite_eq_right (by omega)] at h2; push_cast; omega
    · have h2 := le_fo (M := 1) (P := {(1, y)}) (f := f) (show y - 1 ≤ z by omega)
      have h3 : (1 : ℤ) ≤ T 1 {(1, y)} (y-1) z := by
        rw [T_eq_len (by omega)]
        have hb : box {(1, y)} (0, y-1) (1, z) = {(1, y)} := by
          unfold box; rw [filter_singleton, ite_eq_left]
          exact ⟨⟨Nat.zero_lt_one, by dsimp; omega⟩, ⟨le_rfl, h⟩⟩
        rw [hb]
        have : #({(1, y)} : Finset (ℕ × ℕ)) ≤ len {(1, y)} := by
          unfold len; refine Finset.le_sup (f := card) (mem_filter.2 ⟨mem_powerset_self _, fun a ha b hb hne => ?_⟩)
          rw [mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne
        rw [card_singleton] at this; exact_mod_cast this
      push_cast; omega
  · refine le_antisymm (fo_le fun x hx => ?_) a1
    have h2 := a2 x hx
    have := hf.mono hx hz
    rw [ite_eq_right (by omega)] at h2; omega

/-- The last value `z` for which the new point changes something. -/
def lastOf (Y : ℕ) (o : Option ℕ) : ℕ := match o with
  | some w => w - 1
  | none => Y

theorem lastOf_le {x : ℕ} {o : Option ℕ} (ho : IsNext (tailsOf Y f) x o) : lastOf Y o ≤ Y := by
  rcases o with _ | v
  · exact le_rfl
  · have := (mem_Icc.1 (mem_filter.1 (ho.1 v rfl).1).1).2; change v - 1 ≤ Y; omega

/-- **"A point with the key `y` makes `y` a tail, and the next larger tail, if there is one, disappears."** (`o` is the smallest tail `≥ y`; if it is `y`, then nothing changes.) -/
theorem tails_add (hf : IsProf Y f) (hg : IsProf Y g) {y : ℕ} (h1 : 1 ≤ y) (h2 : y ≤ Y) (h : ∀ z ≤ Y, (g z : ℤ) = fo 1 {(1, y)} f z) {o : Option ℕ}
    (ho : IsNext (tailsOf Y f) (y-1) o) : moveTail Y true y (lastOf Y o) (tailsOf Y f) = tailsOf Y g := by
  have key : ∀ z, y ≤ z → z ≤ Y → (z ≤ lastOf Y o ↔ f z = f (y-1)) := fun z hz hz' => by
    have c1 := cnt_tailsOf hf z hz'; have c2 := cnt_tailsOf hf (y-1) (by omega)
    constructor
    · intro hl
      rw [← c1, ← c2]; unfold cnt; congr 1
      refine filter_congr fun w hw => ⟨fun h3 => ?_, fun h3 => by omega⟩
      by_contra h4
      rcases o with _ | v
      · exact h4 (ho.2 rfl w hw)
      · have := (ho.1 v rfl).2.2 w hw (by omega); have := (ho.1 v rfl).2.1; change z ≤ v - 1 at hl; omega
    · intro he
      by_contra hl
      rcases o with _ | v
      · exact hl hz'
      · obtain ⟨m1, m2, -⟩ := ho.1 v rfl
        have m3 : ¬ z ≤ v - 1 := hl
        have : cnt (tailsOf Y f) (y-1) < cnt (tailsOf Y f) z := by
          refine card_lt_card ⟨fun w hw => ?_, fun hs => ?_⟩
          · rw [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
          · have := (mem_filter.1 (hs (mem_filter.2 ⟨m1, by omega⟩))).2; omega
        omega
  have hv : ∀ z ≤ Y, g z = f z + if y ≤ z ∧ z ≤ lastOf Y o then 1 else 0 := fun z hz => by
    have e := h z hz
    rw [fo_one hf h1 hz] at e
    by_cases hy : y ≤ z
    · rw [ite_eq_left hy] at e
      have e' : g z = max (f z) (f (y-1) + 1) := by exact_mod_cast e
      have m := hf.mono (show y - 1 ≤ z by omega) hz
      by_cases hl : z ≤ lastOf Y o
      · rw [ite_eq_left ⟨hy, hl⟩]; have := (key z hy hz).1 hl; omega
      · rw [ite_eq_right (fun h => hl h.2)]; have := mt (key z hy hz).2 hl; omega
    · rw [ite_eq_right hy] at e; rw [ite_eq_right (fun h => hy h.1)]; exact_mod_cast e
  by_cases hl : y ≤ lastOf Y o
  · refine (tail_moves hf hg hl ?_ hv).2.1
    rcases o with _ | v
    · exact le_rfl
    · have := (mem_Icc.1 (mem_filter.1 (ho.1 v rfl).1).1).2; change v - 1 ≤ Y; omega
  · rcases o with _ | v
    · exact absurd h2 hl
    · obtain ⟨m1, m2, -⟩ := ho.1 v rfl
      have e : v = y := by change ¬ y ≤ v - 1 at hl; omega
      subst e
      have e1 : tailsOf Y g = tailsOf Y f := tailsOf_congr fun z hz => by rw [hv z hz, ite_eq_right (by change ¬ (v ≤ z ∧ z ≤ v - 1); omega), add_zero]
      rw [e1]; unfold moveTail
      rw [ite_eq_left rfl, show lastOf Y (some v) + 1 = v by change v - 1 + 1 = v; omega, insert_erase m1]

variable {c : Par} {A : Arr}

/-- The points at the position `h`, as a block of one position. -/
theorem blk_one {h : ℕ} (hh : 1 ≤ h) : blk 1 (pts c.n c.U A) h = if h ≤ c.n then (match A h with
    | some v => {(1, key c.n c.U h v)}
    | none => ∅) else ∅ := by
  have m : ∀ p, p ∈ blk 1 (pts c.n c.U A) h ↔ ∃ d ∈ pts c.n c.U A, d.1 = h ∧ p = (1, d.2) := fun p => by
    simp only [blk, mem_image, mem_filter, mul_one]
    constructor
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩; exact ⟨d, h1, by omega, by rw [show d.1 - (h - 1) = 1 by omega]⟩
    · rintro ⟨d, h1, h2, rfl⟩; exact ⟨d, ⟨h1, by omega⟩, by rw [show d.1 - (h - 1) = 1 by omega]⟩
  ext p; rw [m]
  split_ifs with h1
  · rcases e : A h with _ | v
    · simp only [notMem_empty, iff_false]; rintro ⟨d, hd, h2, -⟩
      have := (mem_pts.1 hd).2.2.1; rw [h2, e] at this; simp at this
    · simp only [mem_singleton]
      constructor
      · rintro ⟨d, hd, h2, rfl⟩; have := (mem_pts.1 hd).2.2.2; rw [h2, e] at this; rw [this]; rfl
      · rintro rfl; exact ⟨(h, key c.n c.U h v), mem_pts.2 ⟨hh, h1, by simp [e], by simp [e]⟩, rfl, rfl⟩
  · simp only [notMem_empty, iff_false]; rintro ⟨d, hd, h2, -⟩
    have := (mem_pts.1 hd).2.1; omega

end RangeLIS.PaperText.Cube
