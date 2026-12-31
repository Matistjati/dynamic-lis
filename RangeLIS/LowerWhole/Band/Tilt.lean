module

public import RangeLIS.LowerWhole.Band.Order

/-!
# Whole-array lower bound, combinatorial core 5: one unit is lost at a hit

`shifted h`: the labelling `rank 0`, lowered by one after a hit at stage `h` on the chosen line.
`shifted_inc`: it still increases along every increasing step. The ranks with the bin price raised
and lowered by one (`clamp`) detect candidates off the line.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
variable (d : Data) {u v : Core} {h : ℤ}

def clamp (u : Core) : ℤ :=
  max (d.rank 0 u-1) (min (d.rank 0 u)
    (min (d.rank (-1) u+2*d.ell) (d.rank 1 u-2*d.ell)))

def shifted (h : ℤ) (u : Core) : ℤ :=
  if u.a < h ∨ u.a = h ∧ u.s = 0 then d.clamp u else d.rank 0 u-1

theorem shift_bounds (h : ℤ) (u : Core) :
    d.rank 0 u-1 ≤ d.shifted h u ∧ d.shifted h u ≤ d.rank 0 u := by
  unfold shifted clamp
  split <;> omega

theorem drift (δ : ℤ) (hs : u.s = 0) :
    d.rank δ u = d.rank 0 u + δ*(u.z-u.a*d.gap) := by
  have := d.jb
  unfold rank localRank base origin jump total stair price gap
  rw [max_eq_right (by omega : 0 ≤ d.C+1-d.j)]
  simp only [hs, ite_true]
  ring

theorem clamped_gate (hs : u.s = 0) :
    d.clamp u = if u.z = d.line u.a then d.rank 0 u else d.rank 0 u-1 := by
  unfold clamp line
  rw [drift _ 1 hs, drift _ (-1) hs]
  split <;> omega

theorem clamp_inc (p : d.signed = false) (hu : d.Valid u) (hv : d.Valid v)
    (o : Before u v) (k : Smaller u v) : d.clamp u < d.clamp v := by
  have h0 := d.inc p close_zero hu hv o k
  have hl := d.inc p (show close (-1) by unfold close; omega) hu hv o k
  have hr := d.inc p (show close 1 by unfold close; omega) hu hv o k
  unfold clamp
  omega

theorem crossing (p : d.signed = false) (bad : ¬d.good h (d.line h))
    (hu : d.Valid u) (hv : d.Valid v)
    (o : Before u v) (k : Smaller u v)
    (b : u.a < h ∨ u.a = h ∧ u.s = 0) (c : ¬ (v.a < h ∨ v.a = h ∧ v.s = 0)) :
    d.clamp u < d.rank 0 v - 1 := by
  have hh : d.clamp u ≤ d.rank 0 u := by unfold clamp; omega
  rcases b with b | ⟨b, hs⟩
  · have := (d.inc_later close_zero hu hv (by omega) k).2 p (by omega)
    omega
  · rw [clamped_gate _ hs]
    split
    next hx =>
      have bu : ¬d.good u.a u.z := by rwa [hx, b]
      have := d.bad_step p hu hv o k hs bu
      omega
    next => have := d.inc p close_zero hu hv o k; omega

theorem shifted_inc (p : d.signed = false) (bad : ¬d.good h (d.line h))
    (hu : d.Valid u) (hv : d.Valid v)
    (o : Before u v) (k : Smaller u v) : d.shifted h u < d.shifted h v := by
  have hn := d.inc p close_zero hu hv o k
  unfold shifted
  split
  · split
    · exact d.clamp_inc p hu hv o k
    · exact d.crossing p bad hu hv o k ‹_› ‹_›
  · split
    · unfold clamp; omega
    · omega

theorem marker (hp : 1 ≤ h) (g : d.Gate u) (a : u.a = 0) :
    d.shifted h u = d.rank 0 u := by
  have hx : u.z = d.line u.a := by
    simpa [line, a] using g.2.2.2
  rw [shifted, ite_eq_left (by omega), d.clamped_gate g.1, ite_eq_left hx]

theorem after_l (h : ℤ) (hp : 1 ≤ h) (hu : d.Valid u) :
    d.price 0*u.z < d.shifted h u := by
  have := d.shift_bounds h u
  have := d.ja
  have := d.jump_ge close_zero
  have hm := d.base_mono close_zero hu.1 (le_refl u.z)
  have he : d.base 0 0 u.z = d.price 0*u.z+1 := by unfold base origin; ring
  have := d.loc_bounds close_zero hu
  by_cases a : u.a = 0
  · rcases hu.2.2.2.2 with g | s
    · rw [d.marker hp g a, rank]; omega
    · have := d.loc_static close_zero s
      unfold rank at *
      omega
  · have ha := hu.1
    have H := d.base_mono close_zero (show 0+1 ≤ u.a by omega) (le_refl u.z)
    rw [base_next] at H
    unfold rank at *
    omega

end RangeLIS.Lower.Whole.Data
