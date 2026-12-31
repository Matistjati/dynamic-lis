import RangeLIS.PaperText.BDefs

set_option linter.style.longLine false

/-!
# `L`, `ℓ`, `Φ`, `K`, `u_j`, `F_j` and lem:height (Section 18 of paper 1)

`L = ⌊log₂(n+2)⌋ + 1` and `ℓ = ⌊log₂(L+2)⌋ + 1` (Section 2 of paper 1), `Φ = 2^(c ⌊√(L ℓ)⌋)` (thm:main), `K = 2^⌈√(L ℓ)⌉` (Section 12 of paper 1),
`u_0 = 2`, `u_{j+1} = 4 u_j + 4` (eq:uj), `F_j` (lem:recursion). They are written as in the text, with real logarithms and roots.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- `L = ⌊log₂(n+2)⌋ + 1`. -/
noncomputable def L (n : ℕ) : ℕ := ⌊Real.logb 2 ((n : ℝ) + 2)⌋₊ + 1
/-- `ℓ = ⌊log₂(L+2)⌋ + 1`. -/
noncomputable def ell (n : ℕ) : ℕ := ⌊Real.logb 2 ((L n : ℝ) + 2)⌋₊ + 1
/-- `Φ = 2^(c ⌊√(L ℓ)⌋)`. -/
noncomputable def PhiT (c n : ℕ) : ℕ := 2 ^ (c * ⌊Real.sqrt ((L n : ℝ) * ell n)⌋₊)
/-- `⌈√(L ℓ)⌉`. -/
noncomputable def expK (n : ℕ) : ℕ := ⌈Real.sqrt ((L n : ℝ) * ell n)⌉₊
/-- `K = 2^⌈√(L ℓ)⌉`. -/
noncomputable def Kt (n : ℕ) : ℕ := 2 ^ expK n
/-- `u_0 = 2`, `u_{j+1} = 4 u_j + 4`. -/
def u : ℕ → ℕ
  | 0 => 2
  | j + 1 => 4 * u j + 4
/-- `F_0 = c₂ L² K W u_0`, `F_{j+1} = c₂ L² (K W u_{j+1} + F_j)`. -/
def F (c₂ L K W : ℕ) : ℕ → ℕ
  | 0 => c₂ * L ^ 2 * (K * W * u 0)
  | j + 1 => c₂ * L ^ 2 * (K * W * u (j + 1) + F c₂ L K W j)

/-- These are the numbers of the library. -/
theorem L_eq (n : ℕ) : L n = lg n := by
  have := Real.natFloor_logb_natCast 2 (n + 2)
  push_cast at this
  rw [L, this, lg]
theorem ell_eq (n : ℕ) : ell n = lg (lg n) := by
  have := Real.natFloor_logb_natCast 2 (L n + 2)
  push_cast at this
  rw [ell, this, L_eq]; rfl
theorem PhiT_eq (c n : ℕ) : PhiT c n = 2 ^ (c * Nat.sqrt (lg n * lg (lg n))) := by
  have := Real.nat_floor_real_sqrt_eq_nat_sqrt (a := L n * ell n)
  push_cast at this
  rw [PhiT, this, L_eq, ell_eq]

theorem lg_bounds (n : ℕ) : 2 ≤ lg n ∧ n + 2 < 2 ^ lg n ∧ 2 ^ lg n ≤ 2 * (n + 2) := by
  refine ⟨?_, Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
  · have : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    unfold lg; omega
  · have := Nat.pow_log_le_self 2 (x := n + 2) (by omega)
    unfold lg; rw [pow_succ]; omega

/-- (eq:uj) "`u_j ≤ 4^(j+1)`". -/
theorem eq_uj (j : ℕ) : u j ≤ 4 ^ (j + 1) := by
  have h : ∀ j, u j + 2 ≤ 4 ^ (j + 1) := fun j => by
    induction j with
    | zero => decide
    | succ j ih => rw [u, pow_succ]; omega
  exact (Nat.le_add_right _ _).trans (h j)
/-- (eq:uj) "so `u_j = (10·4^j - 4)/3`". -/
theorem eq_uj_closed (j : ℕ) : 3 * u j + 4 = 10 * 4 ^ j := by induction j with
  | zero => rfl
  | succ j ih => rw [u, pow_succ]; omega
theorem u_eq (j : ℕ) : u j = aS j := by induction j with
  | zero => rfl
  | succ j ih => rw [u, ih]; rfl
theorem two_le_u (j : ℕ) : 2 ≤ u j := by cases j <;> simp only [u] <;> omega

/-- The displayed inequality in the proof of lem:height, with `X = L²`: "`F_J ≤ (8 c₂ L²)^(J+1) K W`" for `c₂ ≥ 1`. -/
theorem F_le {c₂ L K W : ℕ} (h2 : 1 ≤ c₂) (hL : 1 ≤ L) (J : ℕ) : F c₂ L K W J ≤ (8 * c₂ * L ^ 2) ^ (J + 1) * (K * W) := by
  have hX : 1 ≤ c₂ * L ^ 2 := Nat.mul_pos h2 (pow_pos hL 2)
  suffices h : ∀ J, F c₂ L K W J ≤ (J + 1) * (4 * (c₂ * L ^ 2)) ^ (J + 1) * (K * W) by
    refine (h J).trans (Nat.mul_le_mul_right _ ?_)
    calc (J + 1) * (4 * (c₂ * L ^ 2)) ^ (J + 1) ≤ 2 ^ (J + 1) * (4 * (c₂ * L ^ 2)) ^ (J + 1) :=
          Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
      _ = (8 * c₂ * L ^ 2) ^ (J + 1) := by rw [← mul_pow]; congr 1; ring
  intro J
  generalize hx : c₂ * L ^ 2 = X at hX
  induction J with
  | zero =>
    simp only [F, u, hx]
    have : X * (K * W * 2) ≤ X * (K * W * 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by norm_num))
    calc _ ≤ _ := this
      _ = _ := by ring
  | succ j ih =>
    have e := eq_uj (j + 1)
    have h1 : 4 ^ (j + 2) * X ≤ (4 * X) ^ (j + 2) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    calc F c₂ L K W (j + 1) = X * u (j + 1) * (K * W) + X * F c₂ L K W j := by simp only [F, hx]; ring
      _ ≤ (4 * X) ^ (j + 2) * (K * W) + 4 * X * ((j + 1) * (4 * X) ^ (j + 1) * (K * W)) := by
          refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul (by omega) ih)
          calc X * u (j + 1) ≤ X * 4 ^ (j + 2) := Nat.mul_le_mul_left _ e
            _ ≤ _ := by rw [mul_comm]; exact h1
      _ = (j + 1 + 1) * (4 * X) ^ (j + 1 + 1) * (K * W) := by ring

/-- "By (eq:height), `J ℓ ≤ √(L ℓ)`. Moreover `ℓ ≤ 2L`, so `ℓ ≤ √(2 L ℓ)`, and `K ≤ 2^(√(L ℓ)+1)`." In whole numbers, with `q = ⌊√(L ℓ)⌋`. -/
theorem height_steps {n J : ℕ} (hJ : J * expK n ≤ L n) :
    let q := ⌊Real.sqrt ((L n : ℝ) * ell n)⌋₊
    1 ≤ q ∧ expK n ≤ q + 1 ∧ J * ell n ≤ q + 1 ∧ ell n ≤ 2 * L n ∧ ell n ≤ 3 * q := by
  intro q
  set r := Real.sqrt ((L n : ℝ) * ell n) with hr
  have h0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r * r = (L n : ℝ) * ell n := Real.mul_self_sqrt (by positivity)
  have hL := lg_bounds n
  have hl := lg_bounds (L n)
  rw [← L_eq] at hL
  have hell : ell n = lg (L n) := by rw [ell_eq, L_eq]
  rw [← hell] at hl
  have h1 : ell n ≤ 2 * L n := by
    have : Nat.log 2 (L n + 2) < L n + 2 := Nat.log_lt_self 2 (by omega)
    rw [hell]; unfold lg; omega
  have ca : r ≤ expK n := Nat.le_ceil r
  have cb : expK n ≤ q + 1 := Nat.ceil_le_floor_add_one r
  have cq : (q : ℝ) ≤ r := Nat.floor_le h0
  have cq' : r < q + 1 := Nat.lt_floor_add_one r
  have hq : 1 ≤ q := by
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ (L n : ℝ) * ell n := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
    push_cast
    nlinarith
  refine ⟨hq, cb, ?_, h1, ?_⟩
  · have hm : 0 < expK n := by
      have : (0 : ℝ) < expK n := by have : (1 : ℝ) ≤ q := by exact_mod_cast hq
                                    linarith
      exact_mod_cast this
    refine le_trans (Nat.le_of_mul_le_mul_right ?_ hm) cb
    have h2 : (L n : ℝ) * ell n ≤ expK n * expK n := by nlinarith
    have h3 : L n * ell n ≤ expK n * expK n := by exact_mod_cast h2
    calc J * ell n * expK n = J * expK n * ell n := by ring
      _ ≤ L n * ell n := Nat.mul_le_mul_right _ hJ
      _ ≤ _ := h3
  · by_contra hc
    have h4 : 3 * q + 1 ≤ ell n := by omega
    have h5 : ell n * ell n ≤ 2 * (L n * ell n) := by nlinarith
    have h6 : L n * ell n < (q + 1) * (q + 1) := by
      have : (L n : ℝ) * ell n < (q + 1) * (q + 1) := by nlinarith
      exact_mod_cast this
    nlinarith

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open B RangeLIS.Corridor

/-- lem:height. "There is a constant `c₀` with `L²(KW+F_J) ≤ 2^(c₀⌊√(L ℓ)⌋)`." Here `W = c₁L⁴`, and `F_J` is the recursion of lem:recursion with
the constants `c₁`, `c₂` of that lemma. `J` is the height of the tree; of it only (eq:height), `J⌈√(L ℓ)⌉ ≤ L`, is used. Difference: the text
says "we may assume `c₂ ≥ 1`"; here this is not needed. -/
theorem lem_height (c₁ c₂ : ℕ) : ∃ c₀ : ℕ, ∀ n J : ℕ, J * expK n ≤ L n →
    L n ^ 2 * (Kt n * (c₁ * L n ^ 4) + F c₂ (L n) (Kt n) (c₁ * L n ^ 4) J) ≤ 2 ^ (c₀ * ⌊Real.sqrt ((L n : ℝ) * ell n)⌋₊) := by
  refine ⟨1 + 6 + 2 + 3 * (c₁ + 4) + 5 * (8 * (c₂ + 1) + 2), fun n J hJ => ?_⟩
  obtain ⟨hq, hm, hJl, -, hl⟩ := height_steps hJ
  set q := ⌊Real.sqrt ((L n : ℝ) * ell n)⌋₊
  have hLl : L n ≤ 2 ^ ell n := by
    have := (lg_bounds (L n)).2.1
    rw [ell_eq, ← L_eq n]; omega
  have hL1 : 1 ≤ L n := by unfold L; omega
  have hl1 : 1 ≤ ell n := by unfold ell; omega
  have pw : ∀ c : ℕ, c ≤ 2 ^ (c * ell n) := fun c => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right c hl1))
  have a2 : L n ^ 2 ≤ 2 ^ (2 * ell n) := by
    calc L n ^ 2 ≤ (2 ^ ell n) ^ 2 := Nat.pow_le_pow_left hLl 2
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have aW : c₁ * L n ^ 4 ≤ 2 ^ ((c₁ + 4) * ell n) := by
    calc c₁ * L n ^ 4 ≤ 2 ^ (c₁ * ell n) * (2 ^ ell n) ^ 4 := Nat.mul_le_mul (pw c₁) (Nat.pow_le_pow_left hLl 4)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have aY : 8 * (c₂ + 1) * L n ^ 2 ≤ 2 ^ ((8 * (c₂ + 1) + 2) * ell n) := by
    calc 8 * (c₂ + 1) * L n ^ 2 ≤ 2 ^ (8 * (c₂ + 1) * ell n) * 2 ^ (2 * ell n) := Nat.mul_le_mul (pw _) a2
      _ = _ := by rw [← pow_add]; congr 1; ring
  have mono : ∀ J, F c₂ (L n) (Kt n) (c₁ * L n ^ 4) J ≤ F (c₂ + 1) (L n) (Kt n) (c₁ * L n ^ 4) J := fun J => by
    induction J with
    | zero => simp only [F]; gcongr; omega
    | succ j ih => simp only [F]; gcongr; omega
  have hF := (mono J).trans (F_le (K := Kt n) (W := c₁ * L n ^ 4) (Nat.le_add_left 1 c₂) hL1 J)
  set Y := 8 * (c₂ + 1) * L n ^ 2
  have hY : 1 ≤ Y := Nat.mul_pos (by omega) (pow_pos hL1 2)
  have hYJ : 1 ≤ Y ^ (J + 1) := Nat.pow_pos hY
  have hYb : Y ^ (J + 1) ≤ 2 ^ ((8 * (c₂ + 1) + 2) * (5 * q)) := by
    calc Y ^ (J + 1) ≤ (2 ^ ((8 * (c₂ + 1) + 2) * ell n)) ^ (J + 1) := Nat.pow_le_pow_left aY _
      _ = 2 ^ ((8 * (c₂ + 1) + 2) * (J * ell n + ell n)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  calc L n ^ 2 * (Kt n * (c₁ * L n ^ 4) + F c₂ (L n) (Kt n) (c₁ * L n ^ 4) J)
      ≤ L n ^ 2 * (Y ^ (J + 1) * (Kt n * (c₁ * L n ^ 4)) + Y ^ (J + 1) * (Kt n * (c₁ * L n ^ 4))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_left _ hYJ) hF)
    _ = 2 * (L n ^ 2 * (Y ^ (J + 1) * (Kt n * (c₁ * L n ^ 4)))) := by ring
    _ ≤ 2 ^ q * (2 ^ (2 * (3 * q)) * (2 ^ ((8 * (c₂ + 1) + 2) * (5 * q)) * (2 ^ (2 * q) * 2 ^ ((c₁ + 4) * (3 * q))))) := by
        refine Nat.mul_le_mul ?_ (Nat.mul_le_mul (a2.trans ?_) (Nat.mul_le_mul hYb (Nat.mul_le_mul ?_ (aW.trans ?_))))
        · exact Nat.le_self_pow (by omega) 2
        · exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hl)
        · exact Nat.pow_le_pow_right (by norm_num) (by omega)
        · exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hl)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring

/-- The condition of lem:height holds for a tree of positive height: for `n = 2^100 - 2`, `L = 101`, `ℓ = 7`, `⌈√(L ℓ)⌉ = 27`, and `J = 3`. -/
example : 3 * expK (2 ^ 100 - 2) ≤ L (2 ^ 100 - 2) := by
  have h : lg (2 ^ 100 - 2) = 101 := by
    have e : 2 ^ 100 - 2 + 2 = 2 ^ 100 := by norm_num
    unfold lg; rw [e, Nat.log_pow (by norm_num)]
  have h' : lg 101 = 7 := by decide
  have hk : expK (2 ^ 100 - 2) ≤ 27 := by
    unfold expK
    rw [L_eq, ell_eq, h, h']
    refine Nat.ceil_le.2 (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  rw [L_eq, h]; omega

end RangeLIS.PaperText
