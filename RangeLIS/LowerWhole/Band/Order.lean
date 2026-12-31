module

public import RangeLIS.LowerWhole.Band.Inner

/-!
# Whole-array lower bound, combinatorial core 4: every increasing step increases the rank

`inc`: for two cores with `u` before and smaller than `v`, `rank δ u < rank δ v` for `δ = -1, 0,
1`. `inc_same`, `inc_later`: stronger inequalities, for a skipped candidate list or a hit.
`rank_bounds`: the range.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
variable (d : Data) {δ : ℤ} {u v : Core}

theorem close_zero : close 0 := by unfold close; omega

theorem jump_ge (e : close δ) : 2*d.j+2 ≤ d.jump δ := by
  have := d.total_ge e
  have := d.p_bounds e
  have := d.ja
  unfold jump
  omega

theorem base_mono (e : close δ) {a b z w : ℤ} (ha : a ≤ b) (hz : z ≤ w) :
    d.base δ a z ≤ d.base δ b w := by
  have := d.ja
  have := d.p_pos e
  have := d.jump_ge e
  have := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ d.jump δ)
  have := Int.mul_le_mul_of_nonneg_left (show z-1 ≤ w-1 by omega)
    (by omega : 0 ≤ d.price δ)
  unfold base origin
  omega

theorem base_next (δ a z : ℤ) :
    d.base δ (a+1) z = d.base δ a z + d.jump δ := by
  unfold base origin
  ring

theorem base_bin (δ a z : ℤ) :
    d.base δ a (z+1) = d.base δ a z + d.price δ := by
  unfold base
  ring

theorem loc_gate (g : d.Gate u) :
    d.localRank δ u ≤ 2*d.j := by
  have := d.ja
  rw [localRank, ite_eq_left g.1]
  split <;> omega

theorem inc_same (e : close δ) (hu : d.Valid u) (hv : d.Valid v) (a : u.a = v.a)
    (o : Before u v) (k : Smaller u v) :
    d.rank δ u ≤ d.rank δ v ∧
    (u.s ≠ 0 ∨ d.good u.a u.z → d.rank δ u < d.rank δ v) ∧
    (d.signed = false → u.s = 0 → ¬d.good u.a u.z → d.rank δ u + 2 ≤ d.rank δ v) := by
  have hs : u.s ≤ v.s := by unfold Before at o; omega
  have ss : d.Static v := by
    rcases hv.2.2.2.2 with g | s
    · have h := g.1
      have hh : 0 ≤ u.s := by
        rcases hu.2.2.2.2 with gg | tt
        · exact le_of_eq gg.1.symm
        · exact le_trans (by omega) tt.1
      unfold Before at o
      unfold Smaller at k
      omega
    · exact s
  unfold rank
  rcases k with hz | ⟨hz, hx⟩
  · have hs' : u.s < v.s := by unfold Before at o; omega
    have H := d.base_mono e a.le (by omega : u.z+1 ≤ v.z)
    rw [base_bin] at H
    rcases hu.2.2.2.2 with g | s
    · have := d.loc_gate (δ := δ) g
      have := d.p_pos e
      have := d.loc_static e ss
      omega
    · have := d.static_next_bin e s ss hs'
      have := s.1
      omega
  · have H : d.base δ u.a u.z = d.base δ v.a v.z := by rw [a, hz]
    rcases hu.2.2.2.2 with g | s
    · have l := d.leave_gate e g ss a hz hx
      rw [H]
      refine ⟨by have := l.1; omega, ?_, ?_⟩
      · intro w
        have := l.2.1 (w.resolve_left (not_not.mpr g.1))
        omega
      · intro p _ bad
        have := l.2.2 p bad
        omega
    · have := d.static_same_bin e s ss a hz hx hs
      have := s.1
      omega

theorem inc_later (e : close δ) (hu : d.Valid u) (hv : d.Valid v) (a : u.a < v.a)
    (k : Smaller u v) :
    d.rank δ u < d.rank δ v ∧
    (d.signed = false → u.s = 0 ∨ v.s ≠ 0 ∨ u.a+1 < v.a → d.rank δ u + 2 ≤ d.rank δ v) := by
  have hz : u.z ≤ v.z := by unfold Smaller at k; omega
  have lu := d.loc_bounds e hu
  have lv := d.loc_bounds e hv
  have hp := d.p_pos e
  have hj := d.jump_ge e
  have hj' : d.jump δ = d.total δ + d.price δ - 2*d.j+1 := rfl
  unfold rank
  by_cases ha : u.a+1 < v.a
  · have H := d.base_mono e (by omega : u.a+1+1 ≤ v.a) hz
    rw [base_next, base_next] at H
    omega
  have he : v.a = u.a+1 := by omega
  rcases k with hz' | ⟨hz', hx⟩
  · have H := d.base_mono e he.ge (by omega : u.z+1 ≤ v.z)
    rw [base_next, base_bin] at H
    omega
  · have H : d.base δ v.a v.z = d.base δ u.a u.z + d.jump δ := by
      rw [he, ← hz', base_next]
    rcases hu.2.2.2.2 with g | s
    · have := d.loc_gate (δ := δ) g
      omega
    · rcases hv.2.2.2.2 with gg | ss
      · have := d.enter_gate e s gg he hz' hx
        have := gg.1
        have := s.1
        omega
      · have q := d.adjacent e s ss he hz' hx
        refine ⟨by have := q.1; omega, ?_⟩
        intro p _
        have := q.2 p
        omega

theorem inc (p : d.signed = false) (e : close δ) (hu : d.Valid u) (hv : d.Valid v)
    (o : Before u v) (k : Smaller u v) : d.rank δ u < d.rank δ v := by
  rcases o with a | ⟨a, oo⟩
  · exact (d.inc_later e hu hv a k).1
  · have H := d.inc_same e hu hv a (Or.inr ⟨a, oo⟩) k
    by_cases w : u.s ≠ 0 ∨ d.good u.a u.z
    · exact H.2.1 w
    · push Not at w
      have := H.2.2 p w.1 w.2
      omega

theorem bad_step (p : d.signed = false) (hu : d.Valid u) (hv : d.Valid v)
    (o : Before u v) (k : Smaller u v)
    (h : u.s = 0) (b : ¬d.good u.a u.z) : d.rank 0 u+2 ≤ d.rank 0 v := by
  rcases o with a | ⟨a, oo⟩
  · exact (d.inc_later close_zero hu hv a k).2 p (.inl h)
  · exact (d.inc_same close_zero hu hv a (Or.inr ⟨a, oo⟩) k).2.2 p h b

end RangeLIS.Lower.Whole.Data
