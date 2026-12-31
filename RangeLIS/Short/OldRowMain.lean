import RangeLIS.Short.OldRowText

/-!
# Old rows: **`lem_old_row`**, lem:old-row with `≲`

`L n = ⌈log₂ (64 (n + 2))⌉` is the logarithm of the text, and `≲` is a factor `L n ^ b` with a constant `b`.  The proof gives `b = a + 10` if a read of the old state costs `L n ^ a`.  (`old_row` in `OldRowText.lean` has the explicit number.)
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Curve (full)
open RangeLIS.Curve.High (First)
open RangeLIS.Curve.Text (L lt_L six_le)

theorem cost_le (n a x Θ m : ℕ) (hx : m + 1 + Θ ≤ x) : fac (L n ^ a) (2 * L n) * (x + 2 * L n * (2 * L n * (9 * Θ))) + m + 2 ≤ L n ^ (a + 10) * x := by
  have six := six_le n
  have p : 1 ≤ L n ^ a := Nat.one_le_pow _ _ (by omega)
  have f : fac (L n ^ a) (2 * L n) ≤ 1260 * (L n ^ a * L n ^ 2) := by
    unfold fac
    have h : (2 * L n + 1) ^ 2 ≤ 9 * L n ^ 2 := by nlinarith
    calc 70 * ((L n ^ a + 1) * (2 * L n + 1) ^ 2) ≤ 70 * ((2 * L n ^ a) * (9 * L n ^ 2)) := by gcongr; omega
      _ = _ := by ring
  have g : x + 2 * L n * (2 * L n * (9 * Θ)) ≤ 37 * (L n ^ 2 * x) := by
    have h1 : x ≤ L n ^ 2 * x := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : L n ^ 2 * Θ ≤ L n ^ 2 * x := Nat.mul_le_mul_left _ (by omega)
    have e : 2 * L n * (2 * L n * (9 * Θ)) = 36 * (L n ^ 2 * Θ) := by ring
    omega
  have k := Nat.mul_le_mul f g
  have e : 1260 * (L n ^ a * L n ^ 2) * (37 * (L n ^ 2 * x)) = 46620 * (L n ^ (a + 4) * x) := by ring
  have r : x ≤ L n ^ (a + 4) * x := Nat.le_mul_of_pos_left _ (by positivity)
  have u : 46656 * (L n ^ (a + 4) * x) ≤ L n ^ 6 * (L n ^ (a + 4) * x) := Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left six 6)
  have v : L n ^ 6 * (L n ^ (a + 4) * x) = L n ^ (a + 10) * x := by ring
  omega

/-- **lem:old-row.**  "Then all `s_j` and all maxima `K_j(s_j)` are found in `≲ 1 + ℓ + ∑ ν_j + Θ` time."

`E`: the live maxima of the `F°_i` and the direct reads, `≲ 1` each (`Old.Good`); `Asked`: the ordered list of requests, the ordered intervals `I_j ∋ s_j` with the runs of `D_j`, and `Θ`.  The answer for `rs[j]` is the pair of the least best row `x` of `K_j` and the maximum `K_j(x)`. -/
theorem lem_old_row (a : ℕ) : ∃ b, ∀ (τ : Type) (E : Old τ) (rs : List Req) (D : ℕ → ℤ → ℤ) (F S : Mat) (r0 r1 c0 c1 i0 i1 : ℤ) (I : ℤ → τ → (ℤ → ℤ) → Prop) (n Θ : ℕ),
    E.Good r0 r1 c0 c1 i0 i1 F S I (L n ^ a) → r0 ≤ r1 → Rising (full i0 i1 r0 r1) F → Rising (full r0 r1 c0 c1) S → Asked rs D F S r0 r1 c0 c1 i0 i1 Θ → r1 - r0 ≤ n → rs.length ≤ n → Θ ≤ n →
    let r := oldRows E r0 r1 c0 c1 (2 * L n) rs
    r.val.length = rs.length ∧
      (∀ j (h : j < rs.length), ∃ x, r.val[j]? = some (x, F rs[j].i x + S x rs[j].z + D j x) ∧ First r0 r1 (fun x => F rs[j].i x + S x rs[j].z + D j x) x) ∧
      r.cost ≤ L n ^ b * (1 + rs.length + (rs.map fun R => R.runs.length).sum + Θ) := by
  refine ⟨a + 10, ?_⟩
  intro τ E rs D F S r0 r1 c0 c1 i0 i1 I n Θ hE hr hF hS h h1 h2 h3
  have t := lt_L n
  have l : L n < 2 ^ L n := Nat.lt_two_pow_self
  have sq : 2 ^ (2 * L n) = 2 ^ L n * 2 ^ L n := by rw [two_mul, pow_add]
  have big : 2 ^ L n ≤ 2 ^ (2 * L n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 18 * (2 * L n) * Θ + 1 < 2 ^ (2 * L n) := by
    rw [sq]
    have x := Nat.mul_le_mul t (Nat.succ_le_of_lt l)
    have y : 18 * (2 * L n) * Θ ≤ 36 * (n * L n) := by
      calc 18 * (2 * L n) * Θ ≤ 18 * (2 * L n) * n := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    have z : 64 * (n + 2) * (L n).succ = 64 * (n * L n) + 128 * L n + 64 * n + 128 := by rw [Nat.succ_eq_add_one]; ring
    omega
  have wide : r1 - r0 ≤ 2 ^ (2 * L n) := by
    have e : ((2 ^ (2 * L n) : ℕ) : ℤ) = 2 ^ (2 * L n) := by push_cast; rfl
    rw [← e]; omega
  obtain ⟨g1, g2, g3⟩ := old_row (L := 2 * L n) hE hr hF hS h wide (by omega) h4
  refine ⟨g1, g2, g3.trans ?_⟩
  have := cost_le n a (1 + rs.length + (rs.map fun R => R.runs.length).sum + Θ) Θ rs.length (by omega)
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _) this

end RangeLIS.Short.OldRow
