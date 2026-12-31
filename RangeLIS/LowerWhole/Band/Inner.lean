module

public import RangeLIS.LowerWhole.Band.Defs

/-!
# Whole-array lower bound, combinatorial core 3: ranks inside one segment

`inner_bounds`, `inner_pair`: the rank inside a run, extended to `max(p, W_t)` offsets, increases
with the offset. `static_same_bin`, `static_next_bin`, `adjacent`: how the ranks of two entries of
one segment compare. `leave_gate`, `enter_gate`: the same for a candidate and an entry of the
segment after or before it.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
variable (d : Data) {δ : ℤ} {u v : Core}

theorem left_run (s : d.Static u) (k : proper u.a u.z) :
    (1 ≤ u.x ∧ u.x ≤ d.middle u.a u.z (d.layer u.s)) ∨
    (d.q < u.x ∧ u.x ≤ d.q+width (d.layer u.s)-d.middle u.a u.z (d.layer u.s)) := by
  simpa only [InRun, k, ite_true] using s.2.2

theorem right_run (s : d.Static u) (k : ¬proper u.a u.z) :
    (-(width (d.layer u.s)-2*d.layer u.s) ≤ u.x ∧ u.x < 0) ∨
    (1 ≤ u.x ∧ u.x ≤ 2*d.layer u.s) := by
  simpa only [InRun, k, ite_false] using s.2.2

theorem middle_mono (a z : ℤ) {t l : ℤ} (h : t ≤ l) :
    d.middle a z t ≤ d.middle a z l ∧ d.middle a z l-d.middle a z t ≤ 3*(l-t) := by
  rcases eq_or_lt_of_le h with e | e
  · rw [e]; omega
  · have := d.mb t a z
    have := d.mb l a z
    unfold middle
    split <;> omega

theorem left_spec (e : close δ) (s : d.Static u) (k : proper u.a u.z) :
    let t := d.layer u.s
    let m := d.middle u.a u.z d.j
    let c := d.bonus δ t
    1 ≤ d.inner δ u ∧ d.inner δ u ≤ d.price δ + c ∧
    ((1 ≤ u.x ∧ u.x ≤ d.q ∧ d.inner δ u = u.x ∧ u.x ≤ m+c) ∨
    (d.q < u.x ∧ m+u.x-d.q ≤ d.inner δ u ∧ d.inner δ u ≤ m+c+u.x-d.q)) := by
  have ht := d.layer_bounds s.1 s.2.1
  have hp := d.p_bounds e
  have hr := d.left_run s k
  have ht' := d.m_bounds u.a u.z (d.layer u.s)
  have hj := d.ja
  have hn := d.middle_mono u.a u.z (le_max_left (d.layer u.s) d.j)
  have hk := d.middle_mono u.a u.z (le_max_right (d.layer u.s) d.j)
  have hj' := d.m_bounds u.a u.z d.j
  by_cases h : d.layer u.s ≤ d.j
  · rw [max_eq_right h] at hn hk
    simp only [inner, k, ite_true, bonus, q, width, max_eq_right h] at *
    split <;> omega
  · rw [max_eq_left (le_of_not_ge h)] at hn hk
    simp only [inner, k, ite_true, bonus, q, width, max_eq_left (le_of_not_ge h)] at *
    split <;> omega

theorem right_spec (e : close δ) (s : d.Static u) (k : ¬proper u.a u.z) :
    let t := d.layer u.s
    let p := d.price δ
    let c := d.bonus δ t
    let r := u.x + if u.x < 0 then 1 else 0
    1 ≤ d.inner δ u ∧ d.inner δ u ≤ p + c ∧ u.x ≠ 0 ∧
    p-2*d.j+r ≤ d.inner δ u ∧ d.inner δ u ≤ p-2*d.j+r+c := by
  have hp := d.p_bounds e
  have ht := d.layer_bounds s.1 s.2.1
  have hr := d.right_run s k
  simp only [inner, k, ite_false, ext_eq, bonus, width] at *
  by_cases b : u.x < 0 <;> simp only [b, ite_true, ite_false] <;> omega

theorem inner_bounds (e : close δ) (s : d.Static u) :
    1 ≤ d.inner δ u ∧ d.inner δ u ≤ d.price δ+d.bonus δ (d.layer u.s) := by
  by_cases k : proper u.a u.z
  · have := d.left_spec e s k
    exact ⟨this.1, this.2.1⟩
  · have := d.right_spec e s k
    exact ⟨this.1, this.2.1⟩

theorem inner_pair (e : close δ) (su : d.Static u) (sv : d.Static v)
    (a : u.a = v.a) (z : u.z = v.z) (x : u.x < v.x) :
    d.inner δ u < d.inner δ v + d.bonus δ (d.layer u.s) := by
  have hn : 0 ≤ d.bonus δ (d.layer u.s) := le_max_left _ _
  by_cases k : proper u.a u.z
  · have hu := d.left_spec e su k
    have hv := d.left_spec e sv (by rwa [← a, ← z])
    simp only [a, z] at hu
    omega
  · have hu := d.right_spec e su k
    have hv := d.right_spec e sv (by rwa [← a, ← z])
    split_ifs at hu hv <;> omega

theorem loc_static (e : close δ) (s : d.Static u) :
    1 ≤ d.localRank δ u ∧ d.localRank δ u ≤ d.total δ + d.price δ := by
  have hh := s.1
  have := d.inner_bounds e s
  have := d.pre_bounds e s.1 s.2.1
  rw [localRank, ite_eq_right (by omega)]
  omega

theorem loc_bounds (e : close δ) (h : d.Valid u) :
    0 ≤ d.localRank δ u ∧ d.localRank δ u ≤ d.total δ + d.price δ := by
  rcases h.2.2.2.2 with hg | hs
  · have := d.ja
    have := d.total_ge e
    have := d.p_pos e
    rw [localRank, ite_eq_left hg.1]
    split <;> omega
  · have := d.loc_static e hs
    omega

theorem static_same_bin (e : close δ) (su : d.Static u) (sv : d.Static v)
    (a : u.a = v.a) (z : u.z = v.z) (x : u.x < v.x) (hs : u.s ≤ v.s) :
    d.localRank δ u < d.localRank δ v := by
  have us := su.1
  have vs := sv.1
  simp only [localRank, show u.s ≠ 0 by omega, show v.s ≠ 0 by omega, ite_false]
  rcases hs.eq_or_lt with h | h
  · -- At an equal height the two extended widths and both trims are identical.
    simp only [inner, a, z, h]
    by_cases k : proper v.a v.z
    · have h1 := d.left_run su (by rwa [a, z])
      have h2 := d.left_run sv k
      have hh := d.m_bounds v.a v.z (d.layer v.s)
      have := d.layer_bounds sv.1 sv.2.1
      have := d.middle_mono v.a v.z (le_max_left (d.layer v.s) d.j)
      simp only [a, z, h, q] at h1
      simp only [k, ite_true, q] at h2 ⊢
      by_cases i : u.x ≤ 2*d.C+2 <;> by_cases i' : v.x ≤ 2*d.C+2 <;>
        simp only [i, i', ite_true, ite_false] <;> omega
    · have := d.right_run su (by rwa [a, z])
      have := d.right_run sv k
      simp only [k, ite_false]
      split_ifs <;> omega
  · have := d.inner_pair e su sv a z x
    have h' := d.pre_mono e (by omega : u.s+1 ≤ v.s)
    rw [pre_succ _ e] at h'
    omega

theorem static_next_bin (e : close δ) (su : d.Static u) (sv : d.Static v)
    (hs : u.s < v.s) : d.localRank δ u < d.price δ + d.localRank δ v := by
  have us := su.1
  have vs := sv.1
  simp only [localRank, show u.s ≠ 0 by omega, show v.s ≠ 0 by omega, ite_false]
  have := d.inner_bounds e su
  have := d.inner_bounds e sv
  have h' := d.pre_mono e (by omega : u.s+1 ≤ v.s)
  rw [pre_succ _ e] at h'
  omega

theorem adjacent (e : close δ) (su : d.Static u) (sv : d.Static v)
    (a : v.a = u.a + 1) (z : u.z = v.z) (x : u.x < v.x) :
    d.localRank δ u < d.jump δ + d.localRank δ v ∧
      (d.signed = false → d.localRank δ u + 2 ≤ d.jump δ + d.localRank δ v) := by
  have us := su.1
  have vs := sv.1
  have nn : 0 ≤ d.bonus δ (d.layer u.s) := le_max_left _ _
  have au := d.pre_bounds e su.1 su.2.1
  have av := d.pre_bounds e sv.1 sv.2.1
  have p := d.p_pos e
  have jp := d.ja
  simp only [localRank, show u.s ≠ 0 by omega, show v.s ≠ 0 by omega, ite_false, jump]
  by_cases k : proper v.a v.z
  · have hu := d.right_spec e su (by unfold proper at *; omega)
    have hv := d.left_spec e sv k
    have mi := d.m_bounds v.a v.z d.j
    have mi' : d.signed = false → 2*d.j ≤ d.middle v.a v.z d.j := by
      have := d.mb d.j v.a v.z
      intro h; simp only [middle,h,Bool.false_eq_true,ite_false]; omega
    have xu := d.right_run su (by unfold proper at *; omega)
    have := d.layer_bounds su.1 su.2.1
    unfold q at hv
    constructor
    · split_ifs at hu <;> omega
    · intro pos
      have := mi' pos
      split_ifs at hu <;> omega
  · have ku : proper u.a u.z := by unfold proper at *; omega
    have hu := d.left_spec e su ku
    have := d.m_bounds u.a u.z d.j
    have hv := d.right_spec e sv k
    have xv := d.right_run sv k
    have := d.layer_bounds sv.1 sv.2.1
    unfold q at hu
    split_ifs at hv <;> omega

theorem leave_gate (e : close δ) (gu : d.Gate u) (sv : d.Static v)
    (a : u.a = v.a) (z : u.z = v.z) (x : u.x < v.x) :
    d.localRank δ u ≤ d.localRank δ v ∧
      (d.good u.a u.z → d.localRank δ u < d.localRank δ v) ∧
      (d.signed = false → ¬d.good u.a u.z → d.localRank δ u + 2 ≤ d.localRank δ v) := by
  have ks := sv.1
  have h := d.left_spec e sv (by rw [← a, ← z]; exact gu.2.1)
  have := d.pre_bounds e sv.1 sv.2.1
  have m := d.mb d.j u.a u.z
  have hj := d.ja
  have := d.jb
  have hx := gu.2.2.1
  simp only [localRank, gu.1, ite_true, show v.s ≠ 0 by omega, ite_false, good]
  unfold high at hx
  simp only [← a, ← z, middle] at h
  rcases d.bit_cases u.a u.z with hb | hb
  · rw [hb, mul_zero] at hx
    simp [hx, hb]
    omega
  · rw [hb, mul_one] at hx
    unfold q at *
    rw [hb, mul_one]
    cases sig : d.signed <;> simp only [sig, ite_true, Bool.false_eq_true,
      Bool.true_eq_false, ite_false, false_implies, and_true] at h ⊢ <;>
      split <;> omega

theorem enter_gate (e : close δ) (su : d.Static u) (gv : d.Gate v)
    (a : v.a = u.a + 1) (z : u.z = v.z) (x : u.x < v.x) :
    d.localRank δ u < d.jump δ + d.localRank δ v := by
  have us := su.1
  have k := gv.2.1
  have h := d.right_spec e su (by unfold proper at *; omega)
  have := d.pre_bounds e su.1 su.2.1
  have all := d.loc_static e su
  have hv := gv.2.2.1
  unfold high at hv
  have hr : d.localRank δ v = if v.x = 0 then 0 else 2*d.j := by
    rw [localRank, ite_eq_left gv.1]
  rw [hr]
  rcases d.bit_cases v.a v.z with hb | hb
  · rw [hb, mul_zero] at hv
    simp only [hv, ite_true, localRank, show u.s ≠ 0 by omega, ite_false, jump]
    split_ifs at h <;> omega
  · rw [hb, mul_one] at hv
    have := d.ja
    have := d.jb
    unfold q at hv
    rw [ite_eq_right (by omega)]
    unfold jump
    omega

end RangeLIS.Lower.Whole.Data
