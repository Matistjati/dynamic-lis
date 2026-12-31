module

public import RangeLIS.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Whole-array lower bound, combinatorial core 2: the numbers of the construction

`Data`: one state of the array, i.e. `C` rows, `A` candidate lists, `w` lines, the current row `j`
and line `ell`, the matrix bits `M` and vector bits `V`, addressed by the bin `z` (`M h a z`
stands for `M[h, (a, (z − a(2C+1))/2)]` at the proper bins). `signed` selects the variant without
a marker, in which the middle of a start run has `2t − M` offsets instead of `2t + M`. `Core`: an
entry that is not in one of the two end lists: stage `a`, layer `s` (`0` for a candidate or the
marker), bin `z`, offset `x`. `Valid` says which cores exist. `rank δ` is the labelling used for
the upper bound; `top` is the target length without the final sentinel. The lemmas are arithmetic
facts about these.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

structure Data where
  C : ℤ
  A : ℤ
  w : ℤ
  j : ℤ
  ell : ℤ
  M : ℤ → ℤ → ℤ → ℤ
  V : ℤ → ℤ → ℤ
  signed : Bool := false -- subtract M from the middle length in the paid-query version
  ja : 1 ≤ j
  jb : j ≤ C
  Ap : 1 ≤ A
  ea : 1 ≤ ell
  eb : ell ≤ w
  mb : ∀ h a z, 0 ≤ M h a z ∧ M h a z ≤ 1
  vb : ∀ a z, 0 ≤ V a z ∧ V a z ≤ 1

structure Core where
  a : ℤ
  s : ℤ -- 0 is the preceding gate, 1..2C are static layers
  z : ℤ
  x : ℤ
  deriving DecidableEq, Repr

def proper (a z : ℤ) : Prop := (z-a) % 2 = 0

instance (a z : ℤ) : Decidable (proper a z) := by unfold proper; infer_instance

def width (t : ℤ) : ℤ := 8*t+8
def close (δ : ℤ) : Prop := -1 ≤ δ ∧ δ ≤ 1

namespace Data
variable (d : Data)

def Z : ℤ := 2*d.w+(d.A+1)*(2*d.C+1)
def q : ℤ := 2*d.C+2
def price (δ : ℤ) : ℤ := 8*d.j+4+δ
def layer (s : ℤ) : ℤ := min s (2*d.C+1-s)
def gap : ℤ := 2*d.C+1-2*d.j
def line (a : ℤ) : ℤ := 2*d.ell + a*d.gap
def bit (a z : ℤ) : ℤ := if a = 0 then 0 else d.V a z
def middle (a z t : ℤ) : ℤ := 2*t + if d.signed then -d.M t a z else d.M t a z
def high (a z : ℤ) : ℤ := d.q * d.bit a z
def good (a z : ℤ) : Prop := d.M d.j a z * d.bit a z = 0
def clear : Prop := ∀ a, 1 ≤ a → a ≤ d.A → d.good a (d.line a)

def Gate (u : Core) : Prop :=
  u.s = 0 ∧ proper u.a u.z ∧ u.x = d.high u.a u.z ∧
  (if u.a = 0 then u.z = 2*d.ell
   else 2+u.a ≤ u.z ∧ u.z ≤ 2*d.w+u.a*(2*d.C-1))

def InRun (a s z x : ℤ) : Prop :=
  let t := d.layer s
  if proper a z then
    (1 ≤ x ∧ x ≤ d.middle a z t) ∨
    (d.q < x ∧ x ≤ d.q + width t - d.middle a z t)
  else
    (-(width t-2*t) ≤ x ∧ x < 0) ∨ (1 ≤ x ∧ x ≤ 2*t)

def Static (u : Core) : Prop := 1 ≤ u.s ∧ u.s ≤ 2*d.C ∧ d.InRun u.a u.s u.z u.x

def Valid (u : Core) : Prop :=
  0 ≤ u.a ∧ u.a ≤ d.A ∧ 1 ≤ u.z ∧ u.z ≤ d.Z ∧ (d.Gate u ∨ d.Static u)

/-- Relative position for two core sites. -/
def _root_.RangeLIS.Lower.Whole.Before (u v : Core) : Prop :=
  u.a < v.a ∨ u.a = v.a ∧
    (u.s < v.s ∨ u.s = v.s ∧ (v.z < u.z ∨ u.s ≠ 0 ∧ u.z = v.z ∧ u.x < v.x))

def _root_.RangeLIS.Lower.Whole.Smaller (u v : Core) : Prop :=
  u.z < v.z ∨ u.z = v.z ∧ u.x < v.x

/-! A rank envelope, with a tilt δ. -/

def _root_.RangeLIS.Lower.Whole.stair (δ n : ℤ) : ℤ := (max 0 n) * (4*(max 0 n) - δ)

def total (δ : ℤ) : ℤ := 2*stair δ (d.C+1-d.j)
def pre (δ s : ℤ) : ℤ :=
  if s ≤ d.C+1 then stair δ (s-d.j)
  else d.total δ-stair δ (2*d.C+2-d.j-s)

def bonus (δ t : ℤ) : ℤ := max 0 (width t - d.price δ)
def ext (δ t : ℤ) : ℤ := max (d.price δ) (width t)

def inner (δ : ℤ) (u : Core) : ℤ :=
  let t := d.layer u.s
  let k := max t d.j
  if proper u.a u.z then
    if u.x ≤ d.q then u.x else d.middle u.a u.z k + u.x-d.q
  else d.ext δ t - 2*k + u.x + if u.x < 0 then 1 else 0

def localRank (δ : ℤ) (u : Core) : ℤ :=
  if u.s = 0 then (if u.x = 0 then 0 else 2*d.j)
  else d.pre δ u.s + d.inner δ u

def jump (δ : ℤ) : ℤ := d.total δ + d.price δ - 2*d.j + 1
def origin (δ a : ℤ) : ℤ := d.price δ + 1 + a*d.jump δ
def base (δ a z : ℤ) : ℤ := d.origin δ a + d.price δ*(z-1)
def rank (δ : ℤ) (u : Core) : ℤ := d.base δ u.a u.z + d.localRank δ u

/-- Score without the final sentinel. -/
def top : ℤ := d.base 0 d.A d.Z + d.total 0 + 2*d.price 0

theorem layer_bounds {s : ℤ} (h : 1 ≤ s) (h' : s ≤ 2 * d.C) :
    1 ≤ d.layer s ∧ d.layer s ≤ d.C := by unfold layer; omega

theorem m_bounds (a z t : ℤ) :
    2*t-1 ≤ d.middle a z t ∧ d.middle a z t ≤ 2*t+1 := by
  have := d.mb t a z
  unfold middle
  split <;> omega

theorem bit_cases (a z : ℤ) : d.bit a z = 0 ∨ d.bit a z = 1 := by
  have := d.vb a z
  unfold bit
  split <;> omega

theorem p_bounds {δ : ℤ} (e : close δ) :
    8*d.j+3 ≤ d.price δ ∧ d.price δ ≤ 8*d.j+5 := by
  unfold price
  unfold close at e
  omega

theorem p_pos {δ : ℤ} (e : close δ) : 2*d.j+2 ≤ d.price δ := by
  have := d.p_bounds e
  have := d.ja
  omega

theorem ext_eq (δ t : ℤ) : d.ext δ t = d.price δ + d.bonus δ t := by
  unfold ext bonus
  omega

theorem total_ge {δ : ℤ} (e : close δ) : 6 ≤ d.total δ := by
  have h : 1 ≤ d.C+1-d.j := by have := d.jb; omega
  unfold total stair
  rw [max_eq_right (by omega : 0 ≤ d.C+1-d.j)]
  have he : 3 ≤ 4*(d.C+1-d.j)-δ := by unfold close at e; omega
  have := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ 4*(d.C+1-d.j)-δ)
  omega

theorem pre_first (δ : ℤ) : d.pre δ 1 = 0 := by
  have := d.ja
  have := d.jb
  unfold pre stair
  rw [ite_eq_left (by omega), max_eq_left (by omega : 1-d.j ≤ 0)]
  simp

theorem pre_last (δ : ℤ) : d.pre δ (2*d.C+1) = d.total δ := by
  have := d.ja
  have := d.jb
  unfold pre stair
  rw [ite_eq_right (by omega), max_eq_left (by omega : 2*d.C+2-d.j-(2*d.C+1) ≤ 0)]
  simp

theorem step {δ : ℤ} (e : close δ) (n : ℤ) :
    stair δ (n+1) = stair δ n + max 0 (8*n+4-δ) := by
  unfold stair
  unfold close at e
  by_cases hn : 0 ≤ n
  · rw [max_eq_right hn, max_eq_right (by omega : 0 ≤ n+1),
        max_eq_right (by omega : 0 ≤ 8*n+4-δ)]
    ring
  · rw [max_eq_left (by omega : n ≤ 0), max_eq_left (by omega : n+1 ≤ 0),
        max_eq_left (by omega : 8*n+4-δ ≤ 0)]
    simp

theorem pre_succ {s δ : ℤ} (e : close δ) :
    d.pre δ (s+1) = d.pre δ s + d.bonus δ (d.layer s) := by
  unfold pre bonus layer price width
  rcases lt_trichotomy s (d.C+1) with h | h | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), min_eq_left (by omega),
        show s+1-d.j = s-d.j+1 by omega, step e]
    congr 2
    omega
  · subst s
    rw [ite_eq_right (by omega), ite_eq_left (by omega), min_eq_right (by omega)]
    unfold total
    have := step e (d.C-d.j)
    rw [show 2*d.C+2-d.j-(d.C+1+1) = d.C-d.j by omega,
        show d.C+1-d.j = d.C-d.j+1 by omega]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), min_eq_right (by omega)]
    have := step e (2*d.C+2-d.j-(s+1))
    rw [show 2*d.C+2-d.j-(s+1)+1 = 2*d.C+2-d.j-s by omega] at this
    omega

theorem pre_mono {δ s t : ℤ} (e : close δ) (h : s ≤ t) : d.pre δ s ≤ d.pre δ t := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s+k := ⟨(t-s).toNat, by omega⟩
  subst t
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.natCast_succ, ← add_assoc, pre_succ _ e]
    exact le_trans ih (le_add_of_nonneg_right (le_max_left _ _))

theorem pre_bounds {δ s : ℤ} (e : close δ) (h : 1 ≤ s) (h' : s ≤ 2 * d.C) :
    0 ≤ d.pre δ s ∧ d.pre δ s + d.bonus δ (d.layer s) ≤ d.total δ := by
  constructor
  · rw [← pre_first d δ]
    exact d.pre_mono e h
  · rw [← d.pre_succ e, ← d.pre_last δ]
    exact d.pre_mono e (by omega)

end Data
end RangeLIS.Lower.Whole
