module

public import RangeLIS.LowerWhole.Band.Path

/-!
# Whole-array lower bound, combinatorial core 9: from one candidate to the next

`to_gate`: every labelling that increases along increasing steps grows, from a candidate of the
line to the next one, by the full amount of the segment between them, if the line has no hit (or,
for the signed variant, plus the gain).
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
open Site
variable (d : Data) {f : Site → ℤ} {T a s r k : ℤ}

def ahead (a s : ℤ) := d.base 0 a (d.lane a s) + d.pre 0 s + d.gain (a+1)
def At (f : Site → ℤ) (a : ℤ) :=
  d.base 0 a (d.line a)+d.jumpIn a + d.gain a ≤ f (K (d.gateOn a))
def offsetMin (a s : ℤ) := if s = d.j then d.first a else 1
def Through (f : Site → ℤ) (a s : ℤ) := ∀ k, d.offsetMin a s ≤ k →
  k ≤ width (d.layer s) → d.ahead a s+k ≤ f (K (d.cell a s k))

theorem ahead_succ (a : ℤ) (e : d.active s) :
    d.ahead a (s+1) = d.ahead a s + width (d.layer s) := by
  have := d.active_rng e
  have hl : d.lane a (s+1) = d.lane a s+1 := by unfold lane; omega
  unfold ahead
  rw [hl, base_bin, pre_succ _ close_zero]
  unfold bonus price width; omega

theorem ahead_first (a : ℤ) : d.ahead a d.j = d.base 0 a (d.line a)+d.gain (a+1) := by
  have := d.jb
  have h : d.pre 0 d.j = 0 := by
    unfold pre stair
    rw [ite_eq_left (by omega)]
    simp
  rw [ahead, lane_first, h, add_zero]

theorem ahead_end (a : ℤ) :
    d.ahead a d.last + width d.j =
    d.base 0 a (d.line (a+1))+d.total 0+d.price 0+d.gain (a+1) := by
  rw [← d.active_ends.2.2.2.2, ← d.ahead_succ a d.active_ends.2.1]
  have hl : d.lane a (d.last+1) = d.line (a+1)+1 := by
    rw [← lane_last]; unfold lane; omega
  have ht : d.pre 0 (d.last+1) = d.total 0 := by
    have := d.jb
    unfold pre last stair
    rw [ite_eq_right (by omega)]
    rw [show 2*d.C+2-d.j-(2*d.C+1-d.j+1) = 0 by omega]
    simp
  rw [ahead, hl, ht, base_bin]; omega

theorem min_bounds (a : ℤ) (e : d.active s) :
    1 ≤ d.offsetMin a s ∧ d.offsetMin a s ≤ width (d.layer s) := by
  have := d.first_bounds a
  have := d.active_rng e
  unfold offsetMin
  unfold width at *
  split <;> omega

theorem march_cells (p : d.Lab f T) (ha : 0 ≤ a) (hb : a ≤ d.A)
    (e : d.active s) (hk : 1 ≤ k)
    (start : d.ahead a s + k ≤ f (K (d.cell a s k))) :
    ∀ r, k ≤ r → r ≤ width (d.layer s) → d.ahead a s+r ≤ f (K (d.cell a s r)) := by
  intro r hr hr'
  exact walk (p := fun i => f (K (d.cell a s i))) hr start
    (fun i h h' => d.sweep_run p ha hb e (by omega) (by omega))

theorem row_first (p : d.Lab f T) (ha : 0 ≤ a) (hb : a ≤ d.A)
    (good : d.good a (d.line a) ∨ d.signed = true) (prev : d.At f a) : d.Through f a d.j := by
  have e := d.active_ends
  have bounds := d.entry_bounds a
  have va := d.at_gate ha hb
  have vw : d.first a ≤ width (d.layer d.j) := by rw [e.2.2.2.1]; exact (d.first_bounds _).2
  have vb := d.at_cell ha hb e.1 bounds.1 (le_trans bounds.2 vw)
  have ord : Earlier (K (d.gateOn a)) (K (d.cell a d.j (d.entry a))) :=
    Or.inr ⟨rfl, .inl d.ja⟩
  have low : Smaller (d.gateOn a) (d.cell a d.j (d.entry a)) :=
    .inr ⟨(d.lane_first a).symm, d.can_enter good⟩
  have h := p.step (K _) (K _) va vb ord ((d.kk va vb).mpr low)
  unfold Through
  rw [offsetMin, ite_eq_left rfl]
  intro k hk hk'
  refine d.march_cells p ha hb e.1 bounds.1 ?_ k (le_trans bounds.2 hk) hk'
  unfold At at prev
  rw [ahead_first, gain_step _ ha]
  have hs : d.entry a = d.jumpIn a+1-d.credit a := rfl
  omega

theorem row_next (p : d.Lab f T) (ha : 0 ≤ a) (hb : a ≤ d.A)
    (e : d.active s) (e' : d.active (s + 1)) (prev : d.Through f a s) :
    d.Through f a (s+1) := by
  have h := d.min_bounds a e
  have r := d.active_rng e'
  have va := d.at_cell ha hb e (le_trans h.1 h.2) le_rfl
  have vb := d.at_cell ha hb e' (le_refl 1) (by have := d.ja; unfold width; omega)
  have hz : d.lane a s < d.lane a (s+1) := by unfold lane; omega
  have hlt : Smaller (d.cell a s (width (d.layer s))) (d.cell a (s+1) 1) := .inl hz
  have ord : Before (d.cell a s (width (d.layer s))) (d.cell a (s+1) 1) :=
    .inr ⟨rfl, .inl (show s < s+1 by omega)⟩
  have t := p.step (K _) (K _) va vb ord ((d.kk va vb).mpr hlt)
  have := prev _ h.2 le_rfl
  unfold Through
  have hh := e.1
  rw [offsetMin, ite_eq_right (by omega)]
  apply d.march_cells p ha hb e' le_rfl
  rw [d.ahead_succ a e]
  omega

theorem reach_end (p : d.Lab f T) (ha : 0 ≤ a) (hb : a ≤ d.A)
    (good : d.good a (d.line a) ∨ d.signed = true) (prev : d.At f a) :
    ∀ k, 1 ≤ k → k ≤ width d.j → d.ahead a d.last+k ≤ f (K (d.cell a d.last k)) := by
  have e := d.active_ends
  have h : d.Through f a d.last := by
    refine march (p := d.Through f a) e.2.2.1.le (d.row_first p ha hb good prev) ?_
    intro i hi hi'
    apply d.row_next p ha hb <;> unfold active <;> unfold last at hi' <;> omega
  have hl := e.2.2.1
  unfold Through at h
  rw [offsetMin, ite_eq_right (by omega), e.2.2.2.2] at h
  exact h

theorem from_clear (mode : d.clear ∨ d.signed = true) (ha : 0 ≤ a) (hb : a ≤ d.A) :
    d.good a (d.line a) ∨ d.signed = true := by
  rcases mode with clear | h
  · left
    rcases ha.eq_or_lt with h | h
    · simp [good, bit, ← h]
    · exact clear a h hb
  · exact .inr h

theorem to_gate (p : d.Lab f T) (mode : d.clear ∨ d.signed = true) (ha : 0 ≤ a) (hb : a < d.A)
    (prev : d.At f a) : d.At f (a+1) := by
  have bound := d.stop_bounds a
  have e := d.active_ends
  have va := d.at_cell ha hb.le e.2.1 bound.1 (by rw [e.2.2.2.2]; exact bound.2)
  have vb := d.at_gate (show 0 ≤ a+1 by omega) (by omega)
  have hlt : Smaller (d.cell a d.last (d.stop a)) (d.gateOn (a+1)) :=
    .inr ⟨d.lane_last a, d.exit_lt a⟩
  have ord : Before (d.cell a d.last (d.stop a)) (d.gateOn (a+1)) :=
    .inl (show a < a+1 by omega)
  have t := p.step (K _) (K _) va vb ord ((d.kk va vb).mpr hlt)
  have := d.reach_end p ha hb.le (d.from_clear mode ha hb.le) prev _ bound.1 bound.2
  have := d.ahead_end a
  rw [At, base_next]
  unfold jump stop at *
  omega

end RangeLIS.Lower.Whole.Data
