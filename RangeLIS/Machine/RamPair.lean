import RangeLIS.Machine.RamArith

/-!
# Reading a pair, and the primitive operations on a pair

`wp_get`: four cells are read. `prim2C_spec`: `prim2C` does what `Final.prim` says.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final (Word)
open RangeLIS.Machine.Sim

variable {R : Size} {Q H : Post} {r : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine}

theorem wp_get {a d₀ d₁ d₂ d₃ : Reg} {p : ℕ} (ha : r a = p) (hp : p + 3 < R.cells) (hw : R.cells < 2 ^ R.w)
    (q : ∀ r', r' d₀ = m p → r' d₁ = m (p + 1) → r' d₂ = m (p + 2) → r' d₃ = m (p + 3) → (∀ i ∉ [22, 23, d₀, d₁, d₂, d₃], r' i = r i) → Q r' m)
    (h1 : a ≠ 23 := by decide) (h2 : [22, 23, d₀, d₁, d₂, d₃].Nodup := by decide) : wp R (get a d₀ d₁ d₂ d₃) Q H r m := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at h2
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩, ⟨c3, c4, c5⟩, ⟨d4, d5⟩, e5, _⟩ := h2
  simp only [get, wp, set, h1, ha, a1, a2, a3, a4, a5, b2, b3, b4, b5, c3, c4, c5, d4, d5, e5, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b2, Ne.symm b3,
    Ne.symm b4, Ne.symm b5, ite_true, ite_false, Nat.add_assoc, Nat.reduceAdd]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, q _ ?_ ?_ ?_ ?_ ?_⟩
  · simp only [set, c3, c4, c5, a2, Ne.symm a2, ite_true, ite_false]
  · simp only [set, d4, d5, a3, Ne.symm a3, ite_true, ite_false]
  · simp only [set, e5, a4, Ne.symm a4, ite_true, ite_false]
  · simp only [set, ite_true]
  · intro i hi
    simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hi
    simp only [set, hi, ite_false]

/-! ### Primitive operations -/

theorem lits (hw : 4 ≤ R.w) : ∀ n, n < 16 → n < 2 ^ R.w := fun n hn => hn.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) hw)

/-- One step of the evaluation of a program without `get`. -/
macro "ev" l:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [isC, mv, out, wp, set, $ls,*, ($l : ∀ n, n < 16 → n < 2 ^ _), Fin.isValue, Fin.reduceEq, ite_true, ite_false, true_and, and_true, Nat.reduceLT, Nat.reduceEqDiff,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, Nat.ofNat_pos, Nat.one_lt_ofNat])

macro "ev" l:term:max : tactic => `(tactic| ev $l [Nat.zero_lt_succ])

variable {s : Final.State} {x v u w : Word} {o : ℤ}

theorem prim2C_spec {f : ℕ → ℕ} (hw : 4 ≤ R.w) (fit : M.L ≤ R.w) (h14 : r 14 = tag u) (h15 : r 15 = payOf f u) (h16 : r 16 = tag w) (h17 : r 17 = payOf f w)
    (h13 : r 13 = o.natAbs) (g : s.get x = some (u, w)) (k0 : o ≠ 0) (k10 : o ≠ 10) (k9 : o ≠ 9) (e : Final.prim M s o x = some v)
    (q : ∀ r', Keep r r' → r' 2 = tag v → r' 3 = payOf f v → Q r' m) : wp R prim2C Q H r m := by
  have l := lits hw
  have hw1 : 1 ≤ R.w := by omega
  unfold Final.prim at e
  rw [ite_eq_right k0, ite_eq_right k10, ite_eq_right k9, g] at e
  simp only [Option.bind_eq_bind, Option.bind_some] at e
  by_cases k1 : o = 1
  · subst k1
    cases e
    rw [show Int.natAbs 1 = 1 from rfl] at h13
    ev l [prim2C, h13]
    exact q _ (by keep) h14 h15
  rw [ite_eq_right k1] at e
  by_cases k2 : o = 2
  · subst k2
    cases e
    rw [show Int.natAbs 2 = 2 from rfl] at h13
    ev l [prim2C, h13]
    exact q _ (by keep) h16 h17
  simp only [k2, ite_false] at e
  split at e
  case h_2 => cases e
  rename_i a c
  obtain ⟨z, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e2 with fz
  cases e2
  have fz : z.natAbs < 2 ^ R.w := fz.trans_le (Nat.pow_le_pow_right (by norm_num) fit)
  have t1 : r 14 ≤ 1 := h14 ▸ tag_le a
  have t2 : r 16 ≤ 1 := h16 ▸ tag_le c
  have v1 : val (r 14) (r 15) = a := by rw [h14, h15]; exact val_tag a
  have v2 : val (r 16) (r 17) = c := by rw [h16, h17]; exact val_tag c
  unfold Final.arith at e1
  split at e1
  · cases e1
    rw [show Int.natAbs 3 = 3 from rfl] at h13
    ev l [prim2C, h13]
    exact addC_spec hw1 t1 t2 (by simp only [set]; exact congrArg₂ _ v1 v2) fz fun r' h => q r' h.1 h.2.1 h.2.2
  · cases e1
    rw [show Int.natAbs 4 = 4 from rfl] at h13
    ev l [prim2C, h13]
    exact subC_spec hw1 t1 t2 (by simp only [set]; exact congrArg₂ _ v1 v2) fz fun r' h => q r' h.1 h.2.1 h.2.2
  · cases e1
    rw [show Int.natAbs 5 = 5 from rfl] at h13
    ev l [prim2C, h13]
    exact mulC_spec hw1 t1 t2 (by simp only [set]; exact congrArg₂ _ v1 v2) fz fun r' h => q r' h.1 h.2.1 h.2.2
  · cases e1
    rw [show Int.natAbs 6 = 6 from rfl] at h13
    ev l [prim2C, h13]
    exact divC_spec hw1 h14 h15 h16 h17 fz fun r' h => q r' h.1 h.2.1 h.2.2
  · cases e1
    rw [show Int.natAbs 7 = 7 from rfl] at h13
    ev l [prim2C, h13]
    exact ltC_spec hw1 h14 h15 h16 h17 fun r' h => q r' h.1 h.2.1 h.2.2
  · cases e1
    rw [show Int.natAbs 8 = 8 from rfl] at h13
    ev l [prim2C, h13]
    exact eqC_spec hw1 h14 h15 h16 h17 fun r' h => q r' h.1 h.2.1 h.2.2
  · cases e1

/-- There are no negative instruction numbers. -/
theorem prim_nonneg (e : Final.prim M s o x = some v) : 0 ≤ o := by
  by_contra neg
  unfold Final.prim at e
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at e
  obtain ⟨⟨u, w⟩, _, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [show o ≠ 1 by omega, show o ≠ 2 by omega, ite_false] at e
  split at e
  · obtain ⟨z, e1, _⟩ := Option.bind_eq_some_iff.1 e
    unfold Final.arith at e1
    split at e1 <;> first | omega | cases e1
  · cases e

end RangeLIS.Ram
