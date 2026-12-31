import RangeLIS.Machine.RamProg

/-!
# Arithmetic with a sign on the RAM

`15` and `17` are the sizes of two numbers, `14` and `16` their signs (`1`: negative). Each of these programs puts sign and size of the result into `2 3`. No number on
the way is larger than the operands or the result, so words of `L` bits are enough.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final (Word)

/-- The registers that the arithmetic does not touch. -/
def Keep (r r' : Reg → ℕ) : Prop := r' 0 = r 0 ∧ r' 1 = r 1 ∧ r' 4 = r 4 ∧ r' 5 = r 5 ∧ r' 6 = r 6 ∧ r' 7 = r 7 ∧ r' 8 = r 8 ∧
  r' 9 = r 9 ∧ r' 20 = r 20 ∧ r' 21 = r 21 ∧ r' 28 = r 28 ∧ r' 29 = r 29

/-- The number with sign `t` and size `p`. -/
def val (t p : ℕ) : ℤ := if t = 0 then p else -p

theorem tag_num (z : ℤ) : tag (.num z) = if z < 0 then 1 else 0 := rfl

theorem natAbs_pos {z : ℤ} {n : ℕ} (h : z = n) : n = z.natAbs := by rw [h, Int.natAbs_natCast]

theorem natAbs_neg {z : ℤ} {n : ℕ} (h : z = -n) : n = z.natAbs := by rw [h, Int.natAbs_neg, Int.natAbs_natCast]

theorem natAbs_lt {z : ℤ} {n : ℕ} (h : z.natAbs < n) : z < n ∧ -z < n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [Int.natAbs_natCast] at h; omega
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at h; omega

theorem val_tag (z : ℤ) : val (tag (.num z)) z.natAbs = z := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [tag_num, Int.natAbs_natCast]; unfold val; split_ifs <;> omega
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [val]
    · rw [tag_num, ite_eq_left (by omega)]; rfl

theorem tag_le (z : ℤ) : tag (.num z) ≤ 1 := by rw [tag_num]; split_ifs <;> omega

variable {R : Size} {Q H : Post} {r : Reg → ℕ} {m : ℕ → ℕ} {z : ℤ}

/-- `z` is in `2 3`. -/
def Result (r : Reg → ℕ) (z : ℤ) (r' : Reg → ℕ) : Prop := Keep r r' ∧ r' 2 = tag (.num z) ∧ r' 3 = z.natAbs

macro "keep" : tactic => `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem two_le {L : ℕ} (h : 1 ≤ L) : 2 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) h

/-- The end of each case: the numbers fit, and the result is right. -/
macro "fin" q:ident : tactic => `(tactic| (
  (repeat' apply And.intro) <;> first
    | omega
    | (refine $q _ ⟨by keep, ?_, ?_⟩
       · simp only [tag_num, set, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;> (split_ifs <;> omega)
       · simp only [set, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;> first | exact natAbs_pos (by omega) | exact natAbs_neg (by omega))))

theorem addC_spec (hw : 1 ≤ R.w) (h1 : r 14 ≤ 1) (h2 : r 16 ≤ 1) (hz : val (r 14) (r 15) + val (r 16) (r 17) = z) (fit : z.natAbs < 2 ^ R.w)
    (q : ∀ r', Result r z r' → Q r' m) : wp R addC Q H r m := by
  have := two_le hw
  have fit := natAbs_lt fit
  subst hz
  unfold val at *
  simp only [addC, norm, isC, wp, set, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  split_ifs at * <;> fin q

theorem subC_spec (hw : 1 ≤ R.w) (h1 : r 14 ≤ 1) (h2 : r 16 ≤ 1) (hz : val (r 14) (r 15) - val (r 16) (r 17) = z) (fit : z.natAbs < 2 ^ R.w)
    (q : ∀ r', Result r z r' → Q r' m) : wp R subC Q H r m := by
  have := two_le hw
  have fit := natAbs_lt fit
  subst hz
  unfold val at *
  simp only [subC, addC, norm, isC, wp, set, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  split_ifs at * <;> fin q

/-- A number that is stored as negative is not zero. -/
theorem tag_pos {a : ℤ} {t p : ℕ} (ha : t = tag (.num a)) (ha' : p = a.natAbs) (h : t ≠ 0) : p ≠ 0 := by
  rw [ha, tag_num] at h
  split_ifs at h with h1
  · rw [ha']; intro h2; have := Int.natAbs_eq_zero.1 h2; omega
  · exact absurd rfl h

section compare

variable {a b : ℤ} (hw : 1 ≤ R.w) (ha : r 14 = tag (.num a)) (ha' : r 15 = a.natAbs) (hb : r 16 = tag (.num b)) (hb' : r 17 = b.natAbs)
include hw ha ha' hb hb'

theorem ltC_spec (q : ∀ r', Result r (if a < b then 1 else 0) r' → Q r' m) : wp R ltC Q H r m := by
  have := two_le hw
  have h1 : r 14 ≤ 1 := ha ▸ tag_le a
  have h2 : r 16 ≤ 1 := hb ▸ tag_le b
  have n1 := tag_pos ha ha'
  have n2 := tag_pos hb hb'
  have e1 := val_tag a
  have e2 := val_tag b
  rw [← ha, ← ha'] at e1
  rw [← hb, ← hb'] at e2
  clear ha ha' hb hb'
  subst e1 e2
  unfold val at *
  simp only [ltC, out, isC, wp, set, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  split_ifs at * <;> fin q

theorem eqC_spec (q : ∀ r', Result r (if a = b then 1 else 0) r' → Q r' m) : wp R eqC Q H r m := by
  have := two_le hw
  have h1 : r 14 ≤ 1 := ha ▸ tag_le a
  have h2 : r 16 ≤ 1 := hb ▸ tag_le b
  have n1 := tag_pos ha ha'
  have n2 := tag_pos hb hb'
  have e1 := val_tag a
  have e2 := val_tag b
  rw [← ha, ← ha'] at e1
  rw [← hb, ← hb'] at e2
  clear ha ha' hb hb'
  subst e1 e2
  unfold val at *
  simp only [eqC, out, isC, wp, set, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  split_ifs at * <;> fin q

end compare

theorem mulC_spec (hw : 1 ≤ R.w) (h1 : r 14 ≤ 1) (h2 : r 16 ≤ 1) (hz : val (r 14) (r 15) * val (r 16) (r 17) = z) (fit : z.natAbs < 2 ^ R.w)
    (q : ∀ r', Result r z r' → Q r' m) : wp R mulC Q H r m := by
  have := two_le hw
  have fit := natAbs_lt fit
  have e : z = if r 14 = r 16 then ((r 15 * r 17 : ℕ) : ℤ) else -((r 15 * r 17 : ℕ) : ℤ) := by
    rw [← hz]
    unfold val
    split_ifs <;> first | omega | (push_cast; ring)
  clear hz
  simp only [mulC, norm, isC, wp, set, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  generalize r 15 * r 17 = n at *
  split_ifs at * <;> fin q

theorem neg_div (n m : ℕ) (h : 0 < m) : (-(n + 1 : ℤ)) / m = -((n / m : ℕ) + 1 : ℤ) := by
  have := Int.negSucc_ediv n (b := (m : ℤ)) (by omega)
  rw [Int.negSucc_eq] at this
  rw [this]
  rfl

/-- `a / b` as on the heap machine: the remainder is not negative. -/
theorem divC_spec (hw : 1 ≤ R.w) {a b : ℤ} (ha : r 14 = tag (.num a)) (ha' : r 15 = a.natAbs) (hb : r 16 = tag (.num b)) (hb' : r 17 = b.natAbs)
    (fit : (a / b).natAbs < 2 ^ R.w) (q : ∀ r', Result r (a / b) r' → Q r' m) : wp R divC Q H r m := by
  have := two_le hw
  have fit := natAbs_lt fit
  have zero : r 17 = 0 → b = 0 := fun h => Int.natAbs_eq_zero.1 (hb' ▸ h)
  have pos : r 14 = 0 → r 17 ≠ 0 → a / b = if r 16 = 0 then ((r 15 / r 17 : ℕ) : ℤ) else -((r 15 / r 17 : ℕ) : ℤ) := by
    intro h1 h2
    rw [ha, tag_num] at h1
    have a0 : 0 ≤ a := by by_contra h; rw [ite_eq_left (by omega)] at h1; cases h1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le a0
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg b
    · have h16 : r 16 = 0 := by rw [hb, tag_num, ite_eq_right (by omega)]
      rw [ite_eq_left h16, ha', hb']; simp
    · rw [Int.natAbs_neg, Int.natAbs_natCast] at hb'
      have h16 : r 16 ≠ 0 := by rw [hb, tag_num, ite_eq_left (by omega)]; decide
      rw [ite_eq_right h16, ha', hb', Int.ediv_neg]; simp
  have neg : r 14 ≠ 0 → r 17 ≠ 0 → 1 ≤ r 15 ∧ a / b = if r 16 = 0 then -(((r 15 - 1) / r 17 + 1 : ℕ) : ℤ) else (((r 15 - 1) / r 17 + 1 : ℕ) : ℤ) := by
    intro h1 h2
    rw [ha, tag_num] at h1
    have a0 : a < 0 := by by_contra h; rw [ite_eq_right h] at h1; exact h1 rfl
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = -(n + 1 : ℤ) := ⟨(-a - 1).toNat, by omega⟩
    have e : r 15 = n + 1 := by rw [ha', Int.natAbs_neg]; rfl
    refine ⟨by omega, ?_⟩
    rw [e, Nat.add_sub_cancel]
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg b
    · rw [Int.natAbs_natCast] at hb'
      have h16 : r 16 = 0 := by rw [hb, tag_num, ite_eq_right (by omega)]
      rw [ite_eq_left h16, hb', neg_div _ _ (by omega)]; push_cast; rfl
    · rw [Int.natAbs_neg, Int.natAbs_natCast] at hb'
      have h16 : r 16 ≠ 0 := by rw [hb, tag_num, ite_eq_left (by omega)]; decide
      rw [ite_eq_right h16, hb', Int.ediv_neg, neg_div _ _ (by omega)]; push_cast; ring
  have t : r 16 ≤ 1 := hb ▸ tag_le b
  simp only [divC, out, norm, isC, wp, set, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  by_cases h17 : r 17 = 0
  · have e : a / b = 0 := by rw [zero h17, Int.ediv_zero]
    rw [e] at q
    simp only [h17, ite_true]
    fin q
  by_cases h14 : r 14 = 0
  · have e := pos h14 h17
    simp only [h17, h14, ite_true, ite_false]
    generalize r 15 / r 17 = n at *
    generalize a / b = z at *
    split_ifs at * <;> fin q
  · obtain ⟨h15, e⟩ := neg h14 h17
    simp only [h17, h14, ite_true, ite_false]
    generalize (r 15 - 1) / r 17 = n at *
    generalize a / b = z at *
    split_ifs at * <;> fin q

end RangeLIS.Ram
