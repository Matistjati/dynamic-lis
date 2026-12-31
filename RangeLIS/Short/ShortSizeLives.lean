import RangeLIS.Short.ShortSizeKitIn
import RangeLIS.Short.ShortSizeBottom
import RangeLIS.Short.PlanBelow

/-!
# Short proof, sizes 13: the lives of the units, and one bound for all levels

**Paper:** `sec:limits`, "words of `O(log n)` bits".

`base W E r = n + now + H + 2`.  A statement about sizes says: all numbers are at most `M`, for each `M ≥ base ^ e`.  The number `e` depends only on the exponent `b` of the sample, so it does not grow from level to level.
`Tame W G`: the numbers of a birth that `Life.Ok` does not bound: the names of the sources lie in `0 … n + 2`, the size `x` is at most `n + 1`, the divider lies in `0 … n`.
`GNum`, `SNum`: the statement about the program of a group, and of a part with one matrix.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

structure Tame (W : Truth) (G : Given) : Prop where
  first : 0 ≤ G.i₀
  last : G.i₀ + G.src.length ≤ (W.n : ℤ) + 2
  size : G.x ≤ W.n + 1
  mid : 0 ≤ G.mid ∧ G.mid ≤ W.n

/-- The random integers are drawn below `2 ^ bits n`. -/
def Drawn (W : Truth) : Prop := ∀ i, W.χ i < 2 ^ bits W.n

def base (W : Truth) (E : Env) (r : Life) : ℕ := W.n + r.now + E.H + 2

/-- All numbers in all states of a group are at most `M`. -/
def GNum (A : GMaker) (E : Env) (P : Truth → Life → Prop) (e : ℕ) (Num : ℕ → A.State → Prop) : Prop :=
  ∀ W r, r.Ok W E → Drawn W → P W r → Tame W r.G → ∀ M, base W E r ^ e ≤ M → ∀ k ≤ r.cs.length, Num M (r.gplay A k)

def SNum (A : SMaker) (E : Env) (P : Truth → Life → Prop) (e : ℕ) (Num : ℕ → A.State → Prop) : Prop :=
  ∀ W r, r.Ok W E → Drawn W → P W r → Tame W r.G → ∀ M, base W E r ^ e ≤ M → ∀ k ≤ r.cs.length, Num M (r.splay A k)

variable {W : Truth} {E : Env} {r : Life} {G : Given} {k e e' M : ℕ}

theorem two_base : 2 ≤ base W E r := Nat.le_add_left _ _

theorem base_up (h : e ≤ e') (hM : base W E r ^ e' ≤ M) : base W E r ^ e ≤ M := (Nat.pow_le_pow_right (by have := two_base (W := W) (E := E) (r := r); omega) h).trans hM

/-- A child has no larger base. -/
theorem base_child {r' : Life} (h : r'.now ≤ r.now) (hM : base W E r ^ e ≤ M) : base W E r' ^ e ≤ M := (Nat.pow_le_pow_left (by unfold base; omega) e).trans hM

theorem GNum.up {A : GMaker} {P P' : Truth → Life → Prop} {Num : ℕ → A.State → Prop} (h : GNum A E P e Num) (he : e ≤ e') (hP : ∀ W r, r.Ok W E → P' W r → P W r) : GNum A E P' e' Num :=
  fun W r ok d p t M hM => h W r ok d (hP W r ok p) t M (base_up he hM)

theorem SNum.up {A : SMaker} {P P' : Truth → Life → Prop} {Num : ℕ → A.State → Prop} (h : SNum A E P e Num) (he : e ≤ e') (hP : ∀ W r, r.Ok W E → P' W r → P W r) : SNum A E P' e' Num :=
  fun W r ok d p t M hM => h W r ok d (hP W r ok p) t M (base_up he hM)

/-! ### The numbers of the analysis -/

theorem small_pow (c : ℕ) {y : ℕ} (hy : 2 ≤ y) : c ≤ y ^ c := (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left hy c)

/-- **All constants of the text are powers of `n + 2`.** -/
theorem nums_poly (b : ℕ) : ∃ c, 4 ≤ c ∧ ∀ n y, 1 ≤ n → n + 2 ≤ y → 12 * n + 5 ≤ y ^ c ∧ Om n ≤ ((y ^ c : ℕ) : ℤ) ∧ 12 * n + Curve.Sample.draws b n ≤ y ^ c ∧ Curve.Sample.bins n ≤ y ^ c ∧ bits n ^ 3 ≤ y ^ c ∧ 2 ^ bits n ≤ y ^ c ∧ L n ≤ y ^ 3 := by
  refine ⟨16 * (3 * b + 20) + 30, by omega, fun n y n1 hy => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * (3 * b + 20) := ⟨_, rfl⟩
  have y2 : 2 ≤ y := by omega
  have y3 : 3 ≤ y := by omega
  have lgn : DynLIS.CubeOuter.lg n ≤ n + 2 := by have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega); unfold DynLIS.CubeOuter.lg; omega
  have b7 := Curve.Rates.bits_le n
  have sq : 9 ≤ y ^ 2 := by nlinarith
  have bt : bits n ≤ y ^ 3 := by
    have : y ^ 3 = y ^ 2 * y := pow_succ y 2
    nlinarith
  have up : ∀ {a z : ℕ}, z ≤ y ^ a → a ≤ c + 30 → z ≤ y ^ (c + 30) := fun h h' => h.trans (Nat.pow_le_pow_right (by omega) h')
  have bp : ∀ j, bits n ^ j ≤ y ^ (3 * j) := fun j => by rw [pow_mul]; exact Nat.pow_le_pow_left bt j
  have p3 : y ^ 3 = y * (y * y) := by ring
  have p4 : 27 * y ≤ y ^ 4 := by nlinarith [pow_succ y 3, pow_succ y 2]
  have dr : Curve.Sample.draws b n ≤ y ^ (c + 15) := by
    unfold Curve.Sample.draws
    rw [← hc, pow_add]
    exact Nat.mul_le_mul (small_pow c y2) (bp 5)
  rw [← hc]
  refine ⟨up (a := 4) (by omega) (by omega), ?_, ?_, up (a := 26) ?_ (by omega), up (a := 9) (bp 3) (by omega), up (a := 28) ?_ (by omega), (L_bits n).trans_le bt⟩
  · have q1 : 8 * (n + 2) ^ 2 ≤ y ^ 6 := by
      calc 8 * (n + 2) ^ 2 ≤ y ^ 4 * y ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hy 2)
        _ = _ := by rw [← pow_add]
    have q2 : 8 * (n + 2) ^ 2 ≤ y ^ (c + 30) := up q1 (by omega)
    unfold Om; exact_mod_cast q2
  · have h1 : y ^ 4 ≤ y ^ (c + 28) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : y ^ (c + 15) ≤ y ^ (c + 28) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 9 * y ^ (c + 28) ≤ y ^ (c + 30) := by rw [show c + 30 = 2 + (c + 28) by omega, pow_add y 2]; exact Nat.mul_le_mul_right _ sq
    omega
  · unfold Curve.Sample.bins
    calc 256 * bits n ^ 6 ≤ y ^ 8 * y ^ 18 := Nat.mul_le_mul (by calc 256 = 2 ^ 8 := by norm_num
                                                                   _ ≤ y ^ 8 := Nat.pow_le_pow_left y2 8) (bp 6)
      _ = _ := by rw [← pow_add]
  · have h1 : 2 ^ DynLIS.CubeOuter.lg n ≤ y ^ 4 := by
      have h0 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ DynLIS.CubeOuter.lg n ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.pow_le_pow_right (by omega) (by unfold DynLIS.CubeOuter.lg; first | omega | (have := Nat.log_mono_right (b := 2) (show n ≤ n + 2 by omega); omega))
      rw [pow_succ] at h2
      omega
    calc 2 ^ bits n ≤ 2 ^ (DynLIS.CubeOuter.lg n * 7) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (2 ^ DynLIS.CubeOuter.lg n) ^ 7 := pow_mul _ _ _
      _ ≤ (y ^ 4) ^ 7 := Nat.pow_le_pow_left h1 7
      _ = _ := by rw [← pow_mul]

end RangeLIS.Short
