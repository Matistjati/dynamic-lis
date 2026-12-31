module

public import RangeLIS.LowerWhole.Band.Upper

/-!
# Whole-array lower bound, combinatorial core 8: the chain along a line

`cell a s k`: the `k`-th entry of the run that the chain of line `ell` uses in layer `s` of
segment `a`; `gateOn a`: its candidate in list `a`. `at_gate`, `at_cell`: these entries exist.
`sweep_run`: a labelling increases by the length of a run along it. `gain`: for the signed
variant, the number of hits on the line.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

theorem walk {l r b : ℤ} {p : ℤ → ℤ}
    (h : l ≤ r) (start : b + l ≤ p l)
    (step : ∀ i, l ≤ i → i < r → p i < p (i + 1)) :
    b+r ≤ p r := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r = l+k := ⟨(r-l).toNat, by omega⟩
  subst r
  induction k with
  | zero => simpa
  | succ k ih =>
    have := ih (by omega) (fun i a b => step i a (by omega))
    have := step (l+k) (by omega) (by omega)
    rw [Int.natCast_succ, ← add_assoc l]
    omega

theorem march {l r : ℤ} {p : ℤ → Prop}
    (h : l ≤ r) (start : p l) (step : ∀ i, l ≤ i → i < r → p i → p (i + 1)) :
    p r := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r = l+k := ⟨(r-l).toNat, by omega⟩
  subst r
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Int.natCast_succ, ← add_assoc l]
    exact step _ (by omega) (by omega) (ih (by omega) (fun i a b => step i a (by omega)))

/-- Sum of scores for integer stages from zero up to, but excluding, the bound. -/
def prefixAux (pay : ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => prefixAux pay n + pay n

def prefixPay (pay : ℤ → ℤ) (a : ℤ) := prefixAux pay a.toNat

theorem prefix_succ (pay : ℤ → ℤ) {a : ℤ} (ha : 0 ≤ a) :
    prefixPay pay (a+1) = prefixPay pay a + pay a := by
  unfold prefixPay
  rw [show (a+1).toNat = a.toNat+1 by omega, prefixAux, Int.toNat_of_nonneg ha]

theorem prefix_mono {pay : ℤ → ℤ} (nonneg : ∀ i, 0 ≤ pay i) {a b : ℤ}
    (ha : 0 ≤ a) (h : a ≤ b) : prefixPay pay a ≤ prefixPay pay b := by
  apply march (p := fun c => prefixPay pay a ≤ prefixPay pay c) h le_rfl
  intro i hi _ ih
  rw [prefix_succ _ (by omega : 0 ≤ i)]
  have := nonneg i
  omega

namespace Data
open Site
variable (d : Data) {a z i s r k : ℤ} {f : Site → ℤ} {T : ℤ}

def active (s : ℤ) := d.j ≤ s ∧ s ≤ 2*d.C+1-d.j
def lane (a s : ℤ) := d.line a + (s-d.j)
def offsetOf (a s z k : ℤ) : ℤ :=
  let t := d.layer s
  if proper a z then
    let m := d.middle a z t
    if k ≤ m then k else d.q+k-m
  else
    let n := width t-2*t
    if k ≤ n then k-n-1 else k-n

def cell (a s k : ℤ) : Core :=
  ⟨a, s, d.lane a s, d.offsetOf a s (d.lane a s) k⟩
def gateOn (a : ℤ) : Core := ⟨a, 0, d.line a, d.high a (d.line a)⟩
def jumpIn (a : ℤ) := 2*d.j*d.bit a (d.line a)
def first (a : ℤ) := d.jumpIn a+1
def last := 2*d.C+1-d.j

theorem line_succ (a : ℤ) : d.line (a+1) = d.line a + d.gap := by
  unfold line; ring

theorem line_ok (a : ℤ) : proper a (d.line a) := by
  unfold proper line gap
  rw [show 2*d.ell + a*(2*d.C+1-2*d.j)-a = 2*(d.ell + a*(d.C-d.j)) by ring]
  omega

theorem line_rng (ha : 0 ≤ a) :
    2+a ≤ d.line a ∧ d.line a ≤ 2*d.w+a*(2*d.C-1) := by
  have := d.ja
  have := d.jb
  have := d.ea
  have := d.eb
  have lo := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d.gap by unfold gap; omega) ha
  have hi := Int.mul_le_mul_of_nonneg_left (show d.gap ≤ 2*d.C-1 by unfold gap; omega) ha
  rw [Int.mul_one] at lo
  unfold line; omega

theorem line_bounds (ha : 0 ≤ a) (hb : a ≤ d.A + 1) :
    1 ≤ d.line a ∧ d.line a ≤ d.Z := by
  have := d.line_rng ha
  have := d.ja
  have := d.jb
  have := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*d.C-1 by omega)
  have := Int.mul_le_mul_of_nonneg_left (show 2*d.C-1 ≤ 2*d.C+1 by omega)
    (show 0 ≤ d.A+1 by omega)
  unfold Z; omega

theorem at_gate (ha : 0 ≤ a) (hb : a ≤ d.A) : d.Valid (d.gateOn a) := by
  have := d.line_bounds ha (by omega)
  refine ⟨ha, hb, this.1, this.2, .inl ⟨rfl, d.line_ok a, rfl, ?_⟩⟩
  simp only [gateOn]
  by_cases h : a = 0
  · simp [h, line]
  · simpa only [h, ite_false] using d.line_rng ha

theorem lane_last (a : ℤ) : d.lane a d.last = d.line (a+1) := by
  rw [line_succ]; unfold lane last gap; omega

theorem lane_first (a : ℤ) : d.lane a d.j = d.line a := by
  unfold lane; omega

theorem active_rng (e : d.active s) :
    1 ≤ s ∧ s ≤ 2*d.C ∧ d.j ≤ d.layer s ∧ d.layer s ≤ d.C := by
  have := d.ja
  unfold active at e
  unfold layer; omega

theorem active_ends : d.active d.j ∧ d.active d.last ∧ d.j < d.last ∧
    d.layer d.j = d.j ∧ d.layer d.last = d.j := by
  have := d.jb
  unfold active last layer; omega

theorem lane_bounds (ha : 0 ≤ a) (hb : a ≤ d.A) (e : d.active s) :
    1 ≤ d.lane a s ∧ d.lane a s ≤ d.Z := by
  have := d.line_bounds ha (by omega)
  have h := d.line_bounds (by omega : 0 ≤ a+1) (by omega)
  rw [line_succ] at h
  unfold active at e
  unfold lane
  unfold gap at h
  omega

theorem at_cell (ha : 0 ≤ a) (hb : a ≤ d.A) (e : d.active s)
    (hk : 1 ≤ k) (hk' : k ≤ width (d.layer s)) : d.Valid (d.cell a s k) := by
  have hl := d.lane_bounds ha hb e
  have h := d.active_rng e
  have := d.m_bounds a (d.lane a s) (d.layer s)
  refine ⟨ha, hb, hl.1, hl.2, .inr ⟨h.1, h.2.1, ?_⟩⟩
  simp only [cell, InRun, offsetOf]
  split_ifs <;> omega

theorem sweep_run (p : d.Lab f T) (ha : 0 ≤ a) (hb : a ≤ d.A) (e : d.active s)
    (hk : 1 ≤ k) (hk' : k + 1 ≤ width (d.layer s)) :
    f (K (d.cell a s k)) < f (K (d.cell a s (k+1))) := by
  have va := d.at_cell ha hb e hk (by omega)
  have vb := d.at_cell ha hb e (by omega) hk'
  have := d.m_bounds a (d.lane a s) (d.layer s)
  have := d.active_rng e
  have hc : (d.cell a s k).x < (d.cell a s (k+1)).x := by
    simp only [cell, offsetOf, q]
    split_ifs <;> omega
  apply p.step (K _) (K _) va vb
  · exact Or.inr ⟨rfl, .inr ⟨rfl, .inr ⟨by simp only [cell]; omega, rfl, hc⟩⟩⟩
  · exact (d.kk va vb).mpr (.inr ⟨rfl,hc⟩)

theorem jump_cases (a : ℤ) :
    (d.high a (d.line a) = 0 ∧ d.jumpIn a = 0) ∨
    (d.high a (d.line a) = d.q ∧ d.jumpIn a = 2*d.j) := by
  unfold high jumpIn
  rcases d.bit_cases a (d.line a) with h | h <;> simp [h]

theorem first_bounds (a : ℤ) : 1 ≤ d.first a ∧ d.first a ≤ width d.j := by
  have := d.jump_cases a
  have := d.ja
  unfold first width; omega

def credit (a : ℤ) := if d.signed then d.M d.j a (d.line a)*d.bit a (d.line a) else 0
def gain (a : ℤ) := prefixPay d.credit a
def entry (a : ℤ) := d.first a - d.credit a

theorem credit_nonneg (a : ℤ) : 0 ≤ d.credit a := by
  have := d.mb d.j a (d.line a)
  unfold credit
  rcases d.bit_cases a (d.line a) with h | h <;> rw [h] <;> split <;> simp
  omega

theorem gain_step (ha : 0 ≤ a) : d.gain (a+1) = d.gain a + d.credit a :=
  prefix_succ d.credit ha

theorem gain_off (p : d.signed = false) (a : ℤ) : d.gain a = 0 := by
  unfold gain prefixPay
  induction a.toNat with
  | zero => rfl
  | succ n ih => rw [prefixAux, ih]; simp [credit,p]

theorem gain_on (p : d.signed = true) (b : ¬d.clear) : 1 ≤ d.gain (d.A+1) := by
  unfold clear at b
  push Not at b
  obtain ⟨a, ha, hb, bad⟩ := b
  have h : 0 ≤ a := by omega
  have cr := d.credit_nonneg a
  have hd : d.credit a ≠ 0 := by simpa [credit,p,good] using bad
  have h1 : d.gain 0 ≤ d.gain a := prefix_mono d.credit_nonneg le_rfl h
  have h2 : d.gain (a+1) ≤ d.gain (d.A+1) :=
    prefix_mono d.credit_nonneg (by omega) (by omega)
  rw [gain_step _ h] at h2
  have h0 : d.gain 0 = 0 := rfl
  omega

theorem entry_bounds (a : ℤ) : 1 ≤ d.entry a ∧ d.entry a ≤ d.first a := by
  have := d.ja
  have := d.mb d.j a (d.line a)
  unfold entry first jumpIn credit
  rcases d.bit_cases a (d.line a) with h | h <;>
    simp only [h, mul_zero, mul_one] <;> split <;> omega

theorem can_enter (e : d.good a (d.line a) ∨ d.signed = true) :
    (d.gateOn a).x < (d.cell a d.j (d.entry a)).x := by
  have := d.ja
  have := d.jb
  have := d.mb d.j a (d.line a)
  have h := d.active_ends.2.2.2.1
  simp only [gateOn, cell, offsetOf, lane_first, h, line_ok, ite_true, entry, first,
    middle, high, jumpIn, credit]
  unfold good at e
  cases hs : d.signed <;> rcases d.bit_cases a (d.line a) with b | b <;>
    simp only [hs, Bool.false_eq_true, ite_true, ite_false, or_false,
      b, mul_zero, mul_one, q] at * <;> split <;> omega

def stop (a : ℤ) := width d.j - 2*d.j + d.jumpIn (a+1)

theorem stop_bounds (a : ℤ) : 1 ≤ d.stop a ∧ d.stop a ≤ width d.j := by
  have := d.jump_cases (a+1)
  have := d.ja
  unfold stop width; omega

theorem exit_lt (a : ℤ) :
    (d.cell a d.last (d.stop a)).x < (d.gateOn (a+1)).x := by
  have := d.line_ok (a+1)
  have h : ¬proper a (d.line (a+1)) := by unfold proper at *; omega
  have := d.ja
  have := d.jb
  have := d.jump_cases (a+1)
  simp only [cell, gateOn, offsetOf, lane_last, h, ite_false, d.active_ends.2.2.2.2, stop]
  unfold q at *
  split <;> omega

end Data
end RangeLIS.Lower.Whole
