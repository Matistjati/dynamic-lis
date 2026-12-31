module

public import RangeLIS.LowerWhole.Band.Sites

/-!
# Whole-array lower bound, combinatorial core 7: the upper bound on the LIS

`upper`: the live entries have LIS at most `top`. `miss`: at most `top − 1` if the chosen line has
a hit. `labels_both`: a labelling of the cores extends to both end lists.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
open Site RangeLIS
variable (d : Data) {z i w k h : ℤ} {u : Core} {xs : List Site}

def numL (z i : ℤ) := d.price 0*(z-1)+i
def numR (z i : ℤ) := d.base 0 d.A z + d.total 0 + d.price 0+i
def envelope (f : Core → ℤ) (m : ℤ) : Site → ℤ
  | L z i => d.numL z i
  | K u => f u
  | R z i => d.numR z i - m

theorem pp : 1 ≤ d.price 0 := by
  have := d.ja
  unfold price
  omega

theorem pr_mono {z w : ℤ} (h : z ≤ w) : d.price 0*z ≤ d.price 0*w :=
  Int.mul_le_mul_of_nonneg_left h (by have := d.pp; omega)

theorem l_interval (e : d.End z i) :
    1 ≤ d.numL z i ∧ d.numL z i ≤ d.price 0*z := by
  unfold End at e
  have := d.pr_mono (by omega : 0 ≤ z-1)
  unfold numL
  rw [Int.mul_zero] at this
  rw [Int.mul_sub, Int.mul_one] at *
  omega

theorem base0 (z : ℤ) : d.base 0 0 z = d.price 0*z+1 := by unfold base origin; ring

theorem pre_right (z : ℤ) :
    d.price 0*z+2 ≤ d.base 0 d.A z + d.total 0 + d.price 0 := by
  have := d.Ap
  have h := d.base_mono close_zero (show 0 ≤ d.A by omega) (le_refl z)
  rw [base0] at h
  have := d.total_ge close_zero
  have := d.pp
  omega

theorem top_ge : d.price 0*d.Z+2 ≤ d.top := by
  have := d.pre_right d.Z
  have := d.pp
  unfold top; omega

theorem top_pos : 1 ≤ d.top := by
  have := d.top_ge
  have h := d.pr_mono d.zp
  rw [Int.mul_one] at h
  have := d.pp
  omega

theorem r_interval (e : d.End z i) :
    d.price 0*z+2 ≤ d.numR z i ∧ d.numR z i ≤ d.top := by
  have := d.pre_right z
  have := d.base_mono close_zero (le_refl d.A) e.2.1
  unfold End at e
  unfold numR top
  omega

theorem ends_inc (e : d.End z i) (e' : d.End w k)
    (o : z < w ∨ z = w ∧ i < k) :
    d.numL z i < d.numL w k ∧ d.numR z i < d.numR w k := by
  unfold numL numR base
  unfold End at e e'
  rcases o with o | ⟨o, o'⟩
  · have := d.pr_mono (show z ≤ w-1 by omega)
    rw [Int.mul_sub, Int.mul_one]
    omega
  · subst w; omega

theorem labels_both (f : Core → ℤ) (m : ℤ) (hm : m ≤ 1)
    (hl : ∀ u, d.Valid u → d.price 0 * u.z < f u)
    (hr : ∀ u, d.Valid u → f u ≤ d.base 0 d.A u.z + d.total 0 + d.price 0 - m)
    (hf : ∀ u v, d.Valid u → d.Valid v → Before u v → Smaller u v → f u < f v) :
    d.Lab (d.envelope f m) (d.top-m) := by
  constructor
  · rintro (⟨z,i⟩ | ⟨u⟩ | ⟨z,i⟩) e
    · exact (d.l_interval e).1
    · change d.Valid u at e
      have := hl u e
      have h := d.pr_mono e.2.2.1
      rw [Int.mul_one] at h
      have := d.pp
      simp only [envelope]; omega
    · change d.End z i at e
      have := d.r_interval e
      have h := d.pr_mono e.1
      rw [Int.mul_one] at h
      have := d.pp
      simp only [envelope]; omega
  · rintro (⟨z,i⟩ | ⟨u⟩ | ⟨z,i⟩) e
    · change d.End z i at e
      have := d.l_interval e
      have := d.pr_mono e.2.1
      have := d.top_ge
      simp only [envelope]; omega
    · change d.Valid u at e
      have := hr u e
      have := d.base_mono close_zero (le_refl d.A) e.2.2.2.1
      have := d.pp
      simp only [envelope, top]; omega
    · change d.End z i at e
      have := d.r_interval e
      simp only [envelope]; omega
  · intro x y ex ey o kk
    cases x <;> cases y <;> simp only [Earlier, Live, envelope] at ex ey o ⊢
    · exact (d.ends_inc ex ey o).1
    · rename_i z i u
      have := d.l_interval ex
      have := d.pr_mono ((d.lk ex ey).mp kk)
      exact lt_of_le_of_lt (by omega : d.numL z i ≤ d.price 0*u.z) (hl u ey)
    · have := d.l_interval ex
      have := d.pr_mono ((d.lr ex ey).mp kk)
      have := d.r_interval ey
      omega
    · exact hf _ _ ex ey o ((d.kk ex ey).mp kk)
    · have := d.base_mono close_zero (le_refl d.A) ((d.kr ex ey).mp kk)
      have := hr _ ex
      unfold End at ey
      unfold numR; omega
    · have := (d.ends_inc ex ey o).2
      omega

theorem rank_exit (hu : d.Valid u) :
    d.rank 0 u ≤ d.base 0 d.A u.z + d.total 0 + d.price 0 := by
  have := d.base_mono close_zero hu.2.1 (le_refl u.z)
  have := d.loc_bounds close_zero hu
  unfold rank; omega

theorem shifted_exit (ha : h ≤ d.A) (hu : d.Valid u) :
    d.shifted h u ≤ d.base 0 d.A u.z + d.total 0 + d.price 0 - 1 := by
  have he := d.rank_exit hu
  have := d.shift_bounds h u
  have au := hu.2.1
  by_cases a : u.a = d.A
  · rcases hu.2.2.2.2 with g | s
    · have := d.loc_gate (δ := 0) g
      have := d.total_ge close_zero
      have := d.p_pos close_zero
      simp only [rank, a] at *
      omega
    · have := s.1
      rw [shifted, ite_eq_right (by omega)]
      omega
  · have := d.ja
    have := d.jump_ge close_zero
    have hh := d.base_mono close_zero (show u.a+1 ≤ d.A by omega) (le_refl u.z)
    rw [base_next] at hh
    have := d.loc_bounds close_zero hu
    unfold rank at *
    omega

theorem upper (p : d.signed = false) (l : d.Laid xs) : (lis (xs.map d.key) : ℤ) ≤ d.top := by
  have r := d.labels_both (d.rank 0) 0 (by omega) (fun u hu => by
    have h := d.base_mono close_zero hu.1 (le_refl u.z)
    rw [base0] at h
    have := d.loc_bounds close_zero hu
    unfold rank; omega) (fun _ hu => by rw [sub_zero]; exact d.rank_exit hu)
    (fun _ _ => d.inc p close_zero)
  rw [sub_zero] at r
  exact Labels.upper r (by have := d.top_pos; omega) l

theorem miss (p : d.signed = false) (l : d.Laid xs) (bad : ¬d.clear) :
    (lis (xs.map d.key) : ℤ) ≤ d.top-1 := by
  unfold clear at bad
  push Not at bad
  obtain ⟨h, hp, ha, b⟩ := bad
  have r := d.labels_both (d.shifted h) 1 (by omega)
    (fun _ hu => d.after_l h hp hu) (fun _ hu => d.shifted_exit ha hu)
    (fun _ _ => d.shifted_inc p b)
  exact Labels.upper r (by have := d.top_pos; omega) l

end RangeLIS.Lower.Whole.Data
