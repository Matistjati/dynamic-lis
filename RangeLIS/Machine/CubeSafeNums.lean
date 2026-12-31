import RangeLIS.Machine.CubeTop

/-!
# The conditions of the outer layers, 1: numbers, budgets, rows of cells

`Setting.Upto X`: every integer with absolute value at most `X` fits into a word. For small helpers of the layers `Slow` and `Space`: such a bound is enough, with an explicit `X`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps DynLIS.CubeOuter WaveLIS
open C.DynLIS.CubeOuter C.RangeLIS

variable {σ : Setting} {X : ℕ}

/-- Every integer with absolute value at most `X` fits. -/
def Setting.Upto (σ : Setting) (X : ℕ) : Prop := X ≤ 2 ^ (σ.L - 1)

theorem Setting.Upto.mono (h : σ.Upto X) {Y : ℕ} (hY : Y ≤ X) : σ.Upto Y := hY.trans h
theorem Setting.Upto.nat (h : σ.Upto X) {a : ℕ} (ha : a ≤ X) : σ.fits a := Setting.nat (ha.trans h)
theorem Setting.Upto.int (h : σ.Upto X) {z : ℤ} (hz : |z| ≤ X) : σ.fits z := σ.small _ ((show z.natAbs ≤ X by rw [Int.abs_eq_natAbs] at hz; omega).trans h)

theorem log2S_upto (h : σ.Upto X) {n : ℕ} (hn : n ≤ X) : log2S.Safe σ n := by
  refine ⟨fun n => n ≤ X, hn, fun n hn => ⟨fun _ => by omega, ?_⟩⟩
  rintro h1 _ rfl
  rw [(SqrtAlg.log2S_spec _).1]
  have : Nat.log 2 (n / 2) ≤ n / 2 := Nat.log_le_self _ _
  exact h.nat (by omega)

theorem powS_upto (h : σ.Upto X) {b : ℕ} (hb : 1 ≤ b) : ∀ {e : ℕ}, b ^ e ≤ X → Slow.powS.Safe σ b e := by
  intro e he
  refine ⟨fun b' e => b' = b ∧ b ^ e ≤ X, ⟨rfl, he⟩, ?_⟩
  rintro _ e ⟨rfl, he⟩
  refine ⟨?_, ?_⟩
  · rintro e' rfl
    exact ⟨rfl, (Nat.pow_le_pow_right hb (Nat.le_succ _)).trans he⟩
  · rintro e' rfl _ rfl
    rw [(DynLIS.CubeOuter.Slow.powS_ok _ _).1]
    exact h.nat (by rw [Nat.mul_comm, ← pow_succ]; exact he)

/-- The factor `n ↦ (log n + 1) ^ e` of the budgets. -/
theorem logpow_upto (h : σ.Upto X) {n e c : ℕ} (hc : 1 ≤ c) (hn : n ≤ X) (he : c * (Nat.log 2 n + 1) ^ e ≤ X) (h1 : Nat.log 2 n + 1 ≤ X) :
    log2S.Safe σ n ∧ σ.fits ((log2S n).val + 1 : ℕ) ∧ Slow.powS.Safe σ ((log2S n).val + 1) e ∧ σ.fits (c * (Slow.powS ((log2S n).val + 1) e).val : ℕ) := by
  rw [(SqrtAlg.log2S_spec _).1, (DynLIS.CubeOuter.Slow.powS_ok _ _).1]
  exact ⟨log2S_upto h hn, h.nat h1, powS_upto h (by omega) ((Nat.le_mul_of_pos_left _ hc).trans he), h.nat he⟩

/-! ### Budgets -/

theorem slowBudget_upto (h : σ.Upto X) {K : Price} {n R c : ℕ} (hc : 1 ≤ K.c) (hn : n + 2 ≤ X) (h1 : Nat.log 2 (n + 2) + 1 ≤ X)
    (hE : K.c * (Nat.log 2 (n + 2) + 1) ^ K.e * ((R + 1) * (R + 1) * (c + 1)) ≤ X) : Slow.budgetS.Safe σ K n R c := by
  have p1 : 1 ≤ K.c * (Nat.log 2 (n + 2) + 1) ^ K.e := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p2 : (R + 1) * (R + 1) * (c + 1) ≤ X := (Nat.le_mul_of_pos_left _ p1).trans hE
  have p3 : 1 ≤ (R + 1) * (R + 1) := Nat.mul_pos (by omega) (by omega)
  have p4 : K.c * (Nat.log 2 (n + 2) + 1) ^ K.e ≤ X := (Nat.le_mul_of_pos_right _ (by positivity)).trans hE
  obtain ⟨a1, a2, a3, a4⟩ := logpow_upto h hc hn p4 h1
  refine ⟨h.nat hn, a1, ?_, ?_, ?_, h.nat ?_, h.nat ?_, h.nat ?_, h.nat ?_, h.nat p2, ?_⟩
  · rintro _ rfl; exact a2
  · rintro _ rfl; exact a3
  · rintro _ rfl _ rfl; exact a4
  · exact (Nat.le_mul_of_pos_right _ (by omega)).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans p2)
  · exact (Nat.le_mul_of_pos_right _ (by omega)).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans p2)
  · exact (Nat.le_mul_of_pos_right _ (by omega)).trans p2
  · exact (Nat.le_mul_of_pos_left _ p3).trans p2
  · rintro _ rfl _ rfl
    rw [(SqrtAlg.log2S_spec _).1, (DynLIS.CubeOuter.Slow.powS_ok _ _).1]
    exact h.nat hE

theorem spaceBudget_upto (h : σ.Upto X) {Q : Price} {N M B R c : ℕ} (hc : 1 ≤ Q.c) (hn : N + M + B + 5 ≤ X) (h1 : Nat.log 2 (N + M + B + 3 + 2) + 1 ≤ X)
    (hE : (Q.c * (Nat.log 2 (N + M + B + 3 + 2) + 1) ^ Q.e * ((R + 1) * (c + 1)) + 4) * (N / M + 2) ≤ X) : Space.budgetS.Safe σ Q N M B R c := by
  have p1 : 1 ≤ Q.c * (Nat.log 2 (N + M + B + 3 + 2) + 1) ^ Q.e := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have q0 : Q.c * (Nat.log 2 (N + M + B + 3 + 2) + 1) ^ Q.e * ((R + 1) * (c + 1)) + 4 ≤ X := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hE
  have q1 : N / M + 2 ≤ X := (Nat.le_mul_of_pos_left _ (by omega)).trans hE
  have p2 : (R + 1) * (c + 1) ≤ X := (Nat.le_mul_of_pos_left _ p1).trans (by omega)
  have p4 : Q.c * (Nat.log 2 (N + M + B + 3 + 2) + 1) ^ Q.e ≤ X := (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_of_add_right_le q0)
  obtain ⟨a1, a2, a3, a4⟩ := logpow_upto h hc (by omega) p4 h1
  refine ⟨h.nat (by omega), h.nat (by omega), h.nat (by omega), h.nat (by omega), a1, ?_, ?_, ?_, h.nat ?_, h.nat ?_, h.nat p2, ?_, ?_, h.nat q1, ?_⟩
  · rintro _ rfl; exact a2
  · rintro _ rfl; exact a3
  · rintro _ rfl _ rfl; exact a4
  · exact (Nat.le_mul_of_pos_right _ (by omega)).trans p2
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans p2
  all_goals
    rintro _ rfl _ rfl
    rw [(SqrtAlg.log2S_spec _).1, (DynLIS.CubeOuter.Slow.powS_ok _ _).1]
    refine h.nat ?_
  · omega
  · exact q0
  · exact hE

/-! ### Rows of cells, boundaries -/

theorem rowS_upto (h : σ.Upto X) {A : Array (Option ℤ)} {hi d w lo : ℕ} (hw : lo + w ≤ X) : Slow.rowS.Safe σ A hi d w lo := by
  refine ⟨fun _ _ _ w lo => lo + w ≤ X, hw, fun A hi d w lo hw => ⟨?_, ?_, ?_⟩⟩
  · rintro _ rfl; omega
  · rintro _ rfl; omega
  · rintro _ rfl; exact h.nat (by omega)

theorem listS_upto (h : σ.Upto X) {d lo : ℕ} {t : DynLIS.CubeOuter.Slow.Row} {f : ℕ → Option ℤ} {acc : List Point} (ht : DynLIS.CubeOuter.Slow.Row.Is d t lo f) (hw : lo + 2 ^ d ≤ X) :
    Slow.listS.Safe σ t lo acc := by
  refine ⟨fun t lo _ => ∃ d, DynLIS.CubeOuter.Slow.Row.Is d t lo f ∧ lo + 2 ^ d ≤ X, ⟨d, ht, hw⟩, ?_⟩
  rintro t lo acc ⟨d, ht, hw⟩
  have parts : ∀ x l r, t = .pair x l r → ∃ d', x = 2 ^ d' ∧ DynLIS.CubeOuter.Slow.Row.Is d' l lo f ∧ DynLIS.CubeOuter.Slow.Row.Is d' r (lo + x) f ∧ lo + x + 2 ^ d' ≤ X := by
    rintro x l r rfl
    cases d with
    | zero => exact ht.elim
    | succ d =>
      obtain ⟨rfl, h1, h2⟩ := ht
      exact ⟨d, rfl, h1, h2, by rw [pow_succ] at hw; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x l r e
    obtain ⟨d', _, _, h2, h3⟩ := parts x l r e
    exact ⟨d', h2, h3⟩
  · intro x l r e
    obtain ⟨d', _, _, h2, h3⟩ := parts x l r e
    exact h.nat (by omega)
  · rintro x l r e _ rfl
    obtain ⟨d', _, h1, h2, h3⟩ := parts x l r e
    exact ⟨d', h1, by omega⟩

theorem bd_upto (h : σ.Upto X) {N M k : ℕ} (hk : k * M + 1 ≤ X) : O7.bd.Safe σ N M k := by
  have e : ((k : ℤ) * (M : ℤ)) = ((k * M : ℕ) : ℤ) := by push_cast; rfl
  refine ⟨?_, ?_⟩ <;> rw [e] <;> exact h.int (by rw [abs_le]; constructor <;> push_cast <;> omega)

end RangeLIS.Machine
