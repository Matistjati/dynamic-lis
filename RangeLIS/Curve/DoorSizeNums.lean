import RangeLIS.Curve.DoorSizeLogsAll

/-!
# The size of the stored numbers, part 16: the numbers that the outermost group is given

**Paper:** `sec:formal`, "The size of the numbers".

**`stage_small`**: the ten numbers `Num` of the outermost group of a plan are at most `(n+2)^4`, from (23a) (`Plan.Fits`).
**`root_fix`**: every number of the fixed part of the group (`fixN`: those ten, the seed with its random integers, the number of bits, the place) is at most `X`, if `(n+2)^9 ≤ X` and the date of the birth is `≤ X`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind RangeLIS.Curve.Rates

/-- All ten numbers are at most `M`. -/
def NumIn (M : ℕ) : Ind.Num → Prop
  | ⟨S, F, V, G, L, D, hi, lo, save, q⟩ => (S ≤ M ∧ F ≤ M ∧ V ≤ M ∧ G ≤ M ∧ L ≤ M) ∧ D ≤ M ∧ hi ≤ M ∧ lo ≤ M ∧ save ≤ M ∧ q ≤ M

theorem par_small {p : Par} {c : ℕ} (h : p.Ok c) (hc : 1 ≤ c) : p.S ≤ p.n ∧ p.F ≤ p.n ∧ p.J 0 ≤ p.n ∧ p.F * p.J 0 ≤ p.n ∧ p.F ^ 3 * p.J 0 ≤ p.n ^ 3 := by
  have f := h.one.2.1
  have j := h.one.2.2.1 0
  have a : p.F * p.J 0 ≤ p.n := ((Nat.le_mul_of_pos_left _ hc).trans h.first).trans h.one.2.2.2
  have b : p.F ≤ p.n := (Nat.le_mul_of_pos_right _ j).trans a
  refine ⟨h.one.2.2.2, b, (Nat.le_mul_of_pos_left _ f).trans a, a, ?_⟩
  calc p.F ^ 3 * p.J 0 = p.F ^ 2 * (p.F * p.J 0) := by ring
    _ ≤ p.n ^ 2 * p.n := Nat.mul_le_mul (Nat.pow_le_pow_left b 2) a
    _ = _ := by ring

theorem pow_up {n i j : ℕ} (h : i ≤ j) : (n + 2) ^ i ≤ (n + 2) ^ j := Nat.pow_le_pow_right (by omega) h

theorem q_small (P : Rates.Plan) {n : ℕ} (hn : 1 ≤ n) (hS : sS P.α n ≤ n) : P.q n ≤ n := by
  have r : ⌈√((n : ℝ) / sS P.α n)⌉₊ ≤ n := by
    refine Nat.ceil_le.2 ((Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg n) ?_)).trans ?_)
    · exact_mod_cast one_le_S hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  unfold Plan.q
  cases P.side
  · exact hS
  · exact r
  · exact r

/-- **The numbers of the outermost group.** -/
theorem stage_small {P : Rates.Plan} {B c n : ℕ} (hF : P.Fits B c n) (hc : 1 ≤ c) : NumIn ((n + 2) ^ 4) (P.stage n B).N := by
  have pn : (P.par n).n = n := by unfold Plan.par; cases P.side <;> rfl
  have pS : (P.par n).S = sS P.α n := by unfold Plan.par; cases P.side <;> rfl
  have pq : (P.par n).q = P.q n := by unfold Plan.par; cases P.side <;> rfl
  obtain ⟨a1, a2, a3, a4, a5⟩ := par_small hF.par hc
  rw [pn] at a1 a2 a3 a4 a5
  have q := q_small P hF.n1 (pS ▸ a1)
  rw [← pq] at q
  have n1 : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have n3 : n + n ^ 3 ≤ (n + 2) ^ 4 := by
    have : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : (n + 2) ≤ (n + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc n + n ^ 3 ≤ (n + 2) ^ 3 * 2 := by omega
      _ ≤ (n + 2) ^ 3 * (n + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have M2 : 2 ≤ (n + 2) ^ 4 := by omega
  have n5 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) _
  have left : NumIn ((n + 2) ^ 4) (Stage.left (P.par n) B).N := by
    show ((P.par n).S ≤ _ ∧ (P.par n).F ≤ _ ∧ (P.par n).J 0 ≤ _ ∧ (P.par n).J 0 ≤ _ ∧ (P.par n).F ≤ _) ∧ (P.par n).F * (P.par n).J 0 ≤ _ ∧ (P.par n).J 0 ≤ _ ∧ (P.par n).F ^ 3 * (P.par n).J 0 ≤ _ ∧ (P.par n).F * (P.par n).J 0 ≤ _ ∧ (P.par n).q ≤ _
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩
  have right : ∀ Js, Js ≤ n → NumIn ((n + 2) ^ 4) (Stage.right (P.par n) Js B).N := fun Js h => by
    show ((P.par n).S ≤ _ ∧ (P.par n).F ≤ _ ∧ Js ≤ _ ∧ (P.par n).J 0 ≤ _ ∧ 2 ≤ _) ∧ Js ≤ _ ∧ (P.par n).J 0 ≤ _ ∧ Js + (P.par n).F ^ 3 * (P.par n).J 0 ≤ _ ∧ Js + (P.par n).F * (P.par n).J 0 ≤ _ ∧ (P.par n).q ≤ _
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩
  have st := hF.stage.num.wide.2.2
  have eS := hF.stage.num.same.1
  have eL : P.side ≠ .right → P.stage n B = Stage.left (P.par n) B := fun h => by
    unfold Plan.stage; cases hP : P.side <;> first | rfl | exact absurd hP h
  by_cases h : P.side = .right
  · have e : P.stage n B = Stage.right (P.par n) (sJs P.α n) B := by unfold Plan.stage; rw [h]
    rw [e] at st eS ⊢
    exact right _ ((Nat.le_mul_of_pos_left _ hc).trans (st.trans (eS.le.trans a1)))
  · rw [eL h]; exact left

theorem two_bits (n : ℕ) : 2 ^ bits n ≤ (n + 2) ^ 9 := by
  have h : 1 < PaperText.Below.NN n := by unfold PaperText.Below.NN; omega
  have a := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
  have p : 0 < Nat.clog 2 (PaperText.Below.NN n) := Nat.clog_pos (by norm_num) h
  have e : 2 ^ bits n = 2 * 2 ^ (Nat.clog 2 (PaperText.Below.NN n)).pred := by
    rw [← pow_succ']; exact congrArg (2 ^ ·) (Nat.succ_pred_eq_of_pos p).symm
  have m : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have nn : 2 * PaperText.Below.NN n ≤ 2 ^ 8 * (n + 2) := by unfold PaperText.Below.NN; omega
  calc 2 ^ bits n ≤ 2 ^ 8 * (n + 2) := by omega
    _ ≤ (n + 2) ^ 8 * (n + 2) := Nat.mul_le_mul_right _ m
    _ = _ := by ring

/-- **Everything that never changes in the outermost group.** -/
theorem root_fix {P : Rates.Plan} {B c D₀ : ℕ} {W : Truth} (hF : P.Fits B c W.n) (hc : 1 ≤ c) (hX : W.X ≤ 12 * W.n) (hχ : ∀ i, W.χ i < 2 ^ bits W.n) {X : ℤ} (h1 : ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X) (h2 : (D₀ : ℤ) ≤ X) :
    Sized X (fixN ⟨(P.stage W.n B).N, W.seed, bits W.n, rootPlace W D₀⟩) := by
  have s := stage_small hF hc
  have t := two_bits W.n
  have l : bits W.n < 2 ^ bits W.n := Nat.lt_two_pow_self
  have h1' : (((W.n + 2) ^ 9 : ℕ) : ℤ) ≤ X := by exact_mod_cast h1
  have u : (W.n + 2) ^ 4 ≤ (W.n + 2) ^ 9 := pow_up (by norm_num)
  have v : 12 * W.n ≤ (W.n + 2) ^ 9 := by
    have : 2 ^ 8 ≤ (W.n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    calc 12 * W.n ≤ 2 ^ 8 * (W.n + 2) := by omega
      _ ≤ (W.n + 2) ^ 8 * (W.n + 2) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have c : ∀ x : ℕ, x ≤ (W.n + 2) ^ 9 → |(x : ℤ)| ≤ X := fun x hx => by
    rw [Nat.abs_cast]; exact (by exact_mod_cast hx : (x : ℤ) ≤ (((W.n + 2) ^ 9 : ℕ) : ℤ)).trans h1'
  generalize (P.stage W.n B).N = N at s ⊢
  obtain ⟨S, F, V, G, L, D, hi, lo, save, q⟩ := N
  obtain ⟨⟨s1, s2, s3, s4, s5⟩, s6, s7, s8, s9, s10⟩ := s
  intro x hx
  unfold fixN rootPlace Truth.seed seedL at hx
  rcases List.mem_append.1 hx with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact c _ (by omega)
    · exact_mod_cast c 0 (by omega)
    · exact c _ (by omega)
    · exact_mod_cast c 0 (by omega)
    · exact c _ (by omega)
    · rw [Nat.abs_cast]; exact h2
  · rcases List.mem_cons.1 h with rfl | h
    · exact c _ (by omega)
    · rcases List.mem_cons.1 h with rfl | h
      · exact c _ (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, x = (W.χ i : ℤ) := by simpa using h
        exact c _ (by have := hχ i; omega)

end RangeLIS.Curve.Size
