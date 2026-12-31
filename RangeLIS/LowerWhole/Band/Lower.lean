module

public import RangeLIS.LowerWhole.Band.Route

/-!
# Whole-array lower bound, combinatorial core 10: the lower bound on the LIS

`lower`: the live entries have LIS at least `top` if the line has no hit (signed: at least `top`
plus the hits on the line). `exact_threshold`: with a marker, the LIS is `top` if and only if the
line has no hit.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
open Site RangeLIS
variable (d : Data) {f : Site → ℤ} {T l r b : ℤ} {xs : List Site}

theorem sweep_ends {g : ℤ → ℤ → ℤ} (hl : 1 ≤ l) (hr : r ≤ d.Z) (ord : l ≤ r)
    (start : b + d.price 0 * (l - 1) + 1 ≤ g l 1)
    (step : ∀ z i w k, d.End z i → d.End w k → z < w ∨ z = w ∧ i < k →
      g z i < g w k) : b+d.price 0*r ≤ g r (d.price 0) := by
  have hp := d.pp
  have block (z : ℤ) (hz : 1 ≤ z) (hz' : z ≤ d.Z)
      (st : b+d.price 0*(z-1)+1 ≤ g z 1) : b+d.price 0*z ≤ g z (d.price 0) := by
    have := walk (p := g z) hp st (fun i a a' => step z i z (i+1)
      ⟨hz, hz', a, a'.le⟩ ⟨hz, hz', by omega, by omega⟩ (.inr ⟨rfl, by omega⟩))
    rw [Int.mul_sub, Int.mul_one] at this
    omega
  apply march (p := fun z => b+d.price 0*z ≤ g z (d.price 0)) ord
    (block l hl (by omega) start)
  intro z a a' h
  apply block _ (by omega) (by omega)
  have := step z (d.price 0) (z+1) 1 ⟨by omega, by omega, hp, le_rfl⟩
    ⟨by omega, by omega, le_rfl, hp⟩ (.inl (by omega))
  rw [add_sub_cancel_right]
  omega

theorem reach_left (p : d.Lab f T) {z : ℤ} (a : 1 ≤ z) (b : z ≤ d.Z) :
    d.price 0*z ≤ f (L z (d.price 0)) := by
  have v : d.End 1 1 := ⟨le_rfl, d.zp, le_rfl, d.pp⟩
  have h := p.pos (L 1 1) v
  have m := d.sweep_ends (g := fun w i => f (L w i)) (b := 0) le_rfl b a
    (by simpa) (fun u i w k e e' o => p.step (L u i) (L w k) e e' o ((d.ll e e').mpr o))
  simpa using m

theorem to_marker (p : d.Lab f T) : d.At f 0 := by
  have := d.Ap
  have e := d.line_bounds (le_refl 0) (by omega)
  have h := d.reach_left p e.1 e.2
  have v : d.End (d.line 0) (d.price 0) := ⟨e.1, e.2, d.pp, le_rfl⟩
  have k := d.at_gate (le_refl 0) (by omega)
  have := p.step (L _ _) (K _) v k trivial ((d.lk v k).mpr le_rfl)
  rw [At, base0, show d.gain 0 = 0 by rfl]
  simp only [jumpIn, bit, ite_true, mul_zero] at *
  omega

theorem to_right (p : d.Lab f T) (mode : d.clear ∨ d.signed = true) (prev : d.At f d.A) :
    d.top+d.gain (d.A+1) ≤ T := by
  have ha := d.Ap
  have hj := d.ja
  have e := d.active_ends
  have hp : 1 ≤ width d.j := by unfold width; omega
  have ha' : 0 ≤ d.A := by omega
  have hh := d.reach_end p ha' le_rfl (d.from_clear mode ha' le_rfl) prev _ hp le_rfl
  rw [ahead_end] at hh
  have va := d.at_cell ha' le_rfl e.2.1 hp (by rw [e.2.2.2.2])
  have z := d.line_bounds (by omega : 0 ≤ d.A+1) le_rfl
  have vb : d.End (d.line (d.A+1)) 1 := ⟨z.1, z.2, le_rfl, d.pp⟩
  have ht := p.step (K _) (R _ _) va vb trivial ((d.kr va vb).mpr (d.lane_last d.A).le)
  have hm := d.sweep_ends (g := fun w i => f (R w i))
    (b := d.origin 0 d.A + d.total 0 + d.price 0 + d.gain (d.A+1)) z.1 le_rfl z.2
    (by unfold base at hh; omega) (fun u i w k a b o =>
      p.step (R u i) (R w k) a b o ((d.rr a b).mpr o))
  have v : d.End d.Z (d.price 0) := ⟨d.zp, le_rfl, d.pp, le_rfl⟩
  have := p.bound (R _ _) v
  unfold top base
  rw [Int.mul_sub, Int.mul_one]
  omega

theorem force (p : d.Lab f T) (mode : d.clear ∨ d.signed = true) : d.top+d.gain (d.A+1) ≤ T := by
  have := d.Ap
  apply d.to_right p mode
  apply march (p := d.At f) (by omega : 0 ≤ d.A) (d.to_marker p)
  exact fun _ a b => d.to_gate p mode a b

theorem lower (l : d.Laid xs) (c : d.clear ∨ d.signed = true) :
    d.top+d.gain (d.A+1) ≤ (lis (xs.map d.key) : ℤ) := by
  obtain ⟨f, p⟩ := Layout.optimal l earlier_asym earlier_trans d.key
  exact d.force p c

theorem exact_threshold (s : d.signed = false) (l : d.Laid xs) :
    (lis (xs.map d.key) : ℤ) = d.top ↔ d.clear := by
  constructor
  · intro h
    by_contra b
    have := d.miss s l b
    omega
  · intro c
    have := d.lower l (.inl c)
    rw [d.gain_off s,add_zero] at this
    exact le_antisymm (d.upper s l) this

end RangeLIS.Lower.Whole.Data
