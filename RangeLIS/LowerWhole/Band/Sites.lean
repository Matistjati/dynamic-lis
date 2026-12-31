module

public import RangeLIS.LowerWhole.Band.Tilt
public import RangeLIS.LowerWhole.Band.Labels

/-!
# Whole-array lower bound, combinatorial core 6: the entries as integers

`Site`: an entry of the left list, a core, or an entry of the right list. `Earlier`: the order of
positions. `key`: the integer value `10·W_C·z + x` of an entry. `kk`, `lk`, `kr`, `lr`, `ll`,
`rr`: comparisons of values, by bins.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

inductive Site
  | L (z i : ℤ)
  | K (u : Core)
  | R (z i : ℤ)
  deriving DecidableEq, Repr
open Site

def Earlier : Site → Site → Prop
  | L z i, L w k | R z i, R w k => z < w ∨ z = w ∧ i < k
  | L _ _, K _ | L _ _, R _ _ | K _, R _ _ => True
  | K u, K v => Before u v
  | _, _ => False

theorem earlier_asym (u v : Site) : Earlier u v → ¬Earlier v u := by
  cases u <;> cases v <;> simp [Earlier, Before] <;> omega

theorem earlier_trans (u v w : Site) : Earlier u v → Earlier v w → Earlier u w := by
  cases u <;> cases v <;> cases w <;> simp [Earlier, Before] <;> omega

namespace Data
variable (d : Data) {u v : Core} {z i w k : ℤ}

def End (z i : ℤ) := 1 ≤ z ∧ z ≤ d.Z ∧ 1 ≤ i ∧ i ≤ d.price 0

def Live : Site → Prop
  | L z i | R z i => d.End z i
  | K u => d.Valid u

def num (z x : ℤ) : ℤ := 10*width d.C*z+x
def key : Site → ℤ
  | L z i => d.num z (-2*width d.C+i-1)
  | R z i => d.num z (2*width d.C+i-1)
  | K u => d.num u.z u.x

def Lab := Labels d.Live Earlier d.key
def Laid := Layout d.Live Earlier

theorem zp : 1 ≤ d.Z := by
  have ha := d.Ap
  have hj := d.ja
  have hj' := d.jb
  have := d.ea
  have := d.eb
  have := Int.mul_nonneg (by omega : 0 ≤ d.A+1) (by omega : 0 ≤ 2*d.C+1)
  unfold Z; omega

theorem offset (hu : d.Valid u) : -width d.C ≤ u.x ∧ u.x < 2*width d.C := by
  have := d.ja
  have := d.jb
  rcases hu.2.2.2.2 with g | s
  · have := g.2.2.1
    unfold high q at this
    rcases d.bit_cases u.a u.z with hb | hb <;> rw [hb] at this <;>
      simp only [width, mul_zero, mul_one] at * <;> omega
  · have := d.layer_bounds s.1 s.2.1
    by_cases h : proper u.a u.z
    · have := d.left_run s h
      have := d.m_bounds u.a u.z (d.layer u.s)
      simp only [q, width] at *
      omega
    · have := d.right_run s h
      simp only [width] at *
      omega

theorem sep {z w x y : ℤ} (h : z < w)
    (hx : x ≤ 3 * width d.C) (hy : -2 * width d.C ≤ y) : d.num z x < d.num w y := by
  have := d.ja
  have := d.jb
  have hp : 1 ≤ width d.C := by unfold width; omega
  have H := Int.mul_le_mul_of_nonneg_left (show z+1 ≤ w by omega)
    (show 0 ≤ 10*width d.C by omega)
  rw [Int.mul_add, Int.mul_one] at H
  unfold num
  omega

theorem num_lt {z w x y : ℤ} (hx : -2 * width d.C ≤ x ∧ x ≤ 3 * width d.C)
    (hy : -2 * width d.C ≤ y ∧ y ≤ 3 * width d.C) :
    d.num z x < d.num w y ↔ z < w ∨ z = w ∧ x < y := by
  rcases lt_trichotomy z w with a | a | a
  · exact iff_of_true (d.sep a hx.2 hy.1) (.inl a)
  · subst w
    unfold num; omega
  · have := d.sep a hy.2 hx.1
    omega

theorem p_le : d.price 0 < width d.C := by
  have := d.jb
  unfold price width
  omega

theorem kk (hu : d.Valid u) (hv : d.Valid v) :
    d.key (K u) < d.key (K v) ↔ Smaller u v := by
  have := d.offset hu
  have := d.offset hv
  unfold key Smaller
  exact d.num_lt (by omega) (by omega)

theorem lk (e : d.End z i) (hu : d.Valid u) :
    d.key (L z i) < d.key (K u) ↔ z ≤ u.z := by
  have := d.offset hu
  have := d.p_le
  unfold End at e
  unfold key
  rw [d.num_lt (by omega) (by omega)]
  omega

theorem kr (hu : d.Valid u) (e : d.End z i) :
    d.key (K u) < d.key (R z i) ↔ u.z ≤ z := by
  have := d.offset hu
  have := d.p_le
  unfold End at e
  unfold key
  rw [d.num_lt (by omega) (by omega)]
  omega

theorem lr (e : d.End z i) (e' : d.End w k) :
    d.key (L z i) < d.key (R w k) ↔ z ≤ w := by
  have := d.p_le
  unfold End at e e'
  unfold key
  rw [d.num_lt (by omega) (by omega)]
  omega

theorem ll (e : d.End z i) (e' : d.End w k) :
    d.key (L z i) < d.key (L w k) ↔ Earlier (L z i) (L w k) := by
  have := d.p_le
  unfold End at e e'
  unfold key Earlier
  rw [d.num_lt (by omega) (by omega)]
  omega

theorem rr (e : d.End z i) (e' : d.End w k) :
    d.key (R z i) < d.key (R w k) ↔ Earlier (R z i) (R w k) := by
  have := d.p_le
  unfold End at e e'
  unfold key Earlier
  rw [d.num_lt (by omega) (by omega)]
  omega

end Data
end RangeLIS.Lower.Whole
