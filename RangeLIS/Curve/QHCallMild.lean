import RangeLIS.Curve.USGen
import RangeLIS.Curve.TMild

/-!
# The prices of the three calls are one `Mild` function

**Paper:** `lem:row-screen`, `cor:row-long`.

`startC`, `moveC`, `setC` (`USGen.lean`) are the prices of one unit at a birth, at an event and for a new family.  `Nums`: the numbers of a generation are below powers of the logarithm and of the constant `K`.  `callC`: one bound for all three; **`callC_mild`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open DynLIS.CubeOuter (Price lg)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Mild Desk₀)
open RangeLIS.Curve.Little (Log)

/-- **The numbers of the searches of one generation**; `e`: at most `n ^ e` events. -/
structure Nums (B : Lab) (P : Price) (e n K : ℕ) : Prop where
  size : B.W.n = n
  base : B.κ₀ ≤ K
  const : B.K ≤ K
  read : B.κ ≤ 5 * K
  own : B.κ' ≤ 5 * K + P.unit n (5 * K)
  room : B.N ≤ 2 * n ^ e + 2
  events : B.H ≤ n ^ e

/-- The price of a read through the restricted oracles. -/
def readC (P : Price) (n K : ℕ) : ℕ := 5 * K + P.unit n (5 * K)

/-- The most terms of a generation (`Body.terms_le`, with `S ≤ n`). -/
def termsC (n K : ℕ) : ℕ := 4 * K ^ 3 * n

/-- **One price for all calls.**  `P`: a selector; `P₂`: the table; `P₄`: an adoption; `P₅`, `P₆`: new weights of a layer and of a flat term. -/
def callC (P P₂ P₄ P₅ P₆ : Price) (e n K : ℕ) : ℕ :=
  (P.unit n (5 * K) + P₂.unit n 0 + Log.price.1.unit (2 * n ^ e + 2) 0 + K + bits n + 4 + e + 6) +
  (P₄.unit (n + K * ((n + 1) * n ^ e)) (readC P n K) * (K + 1) + 3 * Log.price.1.unit (2 * n ^ e + 2) 0 + readC P n K + 3 * K + 4 + K + 4) +
  (dealP K (P₂.unit (termsC n K) 0) + 2 * P₂.unit (termsC n K) 0 + 2 * (K + (K + 1) * (P₅.unit n (readC P n K) + P₆.unit n (readC P n K) + 3 * P₂.unit n 0 + 3 * Log.price.1.unit (2 * n ^ e + 2) 0 + 4) + 2) + 3)

theorem callC_mild (P P₂ P₄ P₅ P₆ : Price) (e : ℕ) : Mild (callC P P₂ P₄ P₅ P₆ e) := by
  have b : Mild fun n _ => bits n := ⟨1, fun n K hK => by rw [pow_one, pow_one]; exact (by omega : bits n ≤ 2 * bits n).trans (Nat.le_mul_of_pos_right _ hK)⟩
  have r : Mild (readC P) := ((Mild.const 5).mul Mild.self).add (Mild.unit P ((Mild.const 5).mul Mild.self))
  have lN : Mild fun n _ => lg (2 * n ^ e + 2) := Mild.lg_sum (Mild.lg_prod (Mild.lg_of_mild (Mild.const _)) (Mild.lg_npow e)) (Mild.lg_of_mild (Mild.const _))
  have uN : Mild fun n _ => Log.price.1.unit (2 * n ^ e + 2) 0 := Mild.unit_at _ lN (Mild.const 0)
  have lm : Mild fun n K => lg (termsC n K) := Mild.lg_prod (Mild.lg_of_mild ((Mild.const 4).mul (Mild.self.pow 3))) Mild.log
  have um : Mild fun n K => P₂.unit (termsC n K) 0 := Mild.unit_at _ lm (Mild.const 0)
  have l4 : Mild fun n K => lg (n + K * ((n + 1) * n ^ e)) := Mild.lg_sum Mild.log (Mild.lg_prod (Mild.lg_of_mild Mild.self) (Mild.lg_prod (Mild.lg_sum Mild.log (Mild.lg_of_mild (Mild.const _))) (Mild.lg_npow e)))
  have u4 : Mild fun n K => P₄.unit (n + K * ((n + 1) * n ^ e)) (readC P n K) := Mild.unit_at _ l4 r
  have uP := Mild.unit P ((Mild.const 5).mul Mild.self)
  have u2 : Mild fun n _ => P₂.unit n 0 := Mild.unit _ (Mild.const 0)
  have u5 := Mild.unit P₅ r
  have u6 := Mild.unit P₆ r
  unfold callC dealP
  mild

theorem lg_le {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b := DynLIS.CubeBlock.K3.lg_le_of_lt (lt_of_le_of_lt (by omega) (DynLIS.CubeBlock.K3.lt_two_pow_lg b))

theorem unit_le (P : Price) {a b κ κ' : ℕ} (h : a ≤ b) (h' : κ ≤ κ') : P.unit a κ ≤ P.unit b κ' := by
  have := lg_le h
  unfold Price.unit; gcongr

variable {B : Lab} {P P₂ P₄ P₅ P₆ : Price} {e n K : ℕ}

theorem startC_le (h : Nums B P e n K) {x : Desk₀} (hb : x.kit.b = bits n) : Lab.startC B x P P₂ e ≤ callC P P₂ P₄ P₅ P₆ e n K := by
  have h1 : P.unit B.W.n B.κ ≤ P.unit n (5 * K) := unit_le _ h.size.le h.read
  have h2 : Log.price.1.unit B.N 0 ≤ Log.price.1.unit (2 * n ^ e + 2) 0 := unit_le _ h.room le_rfl
  have := h.const
  have h3 : P₂.unit B.W.n 0 ≤ P₂.unit n 0 := unit_le _ h.size.le le_rfl
  unfold Lab.startC callC
  rw [hb]
  omega

theorem moveC_le (h : Nums B P e n K) : Lab.moveC B P₄ ≤ callC P P₂ P₄ P₅ P₆ e n K := by
  have k := h.const
  have k' : B.κ' ≤ readC P n K := h.own
  have h1 : P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) ≤ P₄.unit (n + K * ((n + 1) * n ^ e)) (readC P n K) * (K + 1) := Nat.mul_le_mul (unit_le _ (by rw [h.size]; have := h.events; gcongr) k') (Nat.succ_le_succ k)
  have h2 : Log.price.1.unit B.N 0 ≤ Log.price.1.unit (2 * n ^ e + 2) 0 := unit_le _ h.room le_rfl
  unfold Lab.moveC callC
  omega

theorem setC_le (h : Nums B P e n K) {m : ℕ} (hm : m ≤ termsC n K) : Lab.setC B P₅ P₆ P₂ m ≤ callC P P₂ P₄ P₅ P₆ e n K := by
  have k := h.const
  have k0 := h.base
  have k' : B.κ' ≤ readC P n K := h.own
  have h1 : P₂.unit m 0 ≤ P₂.unit (termsC n K) 0 := unit_le _ hm le_rfl
  have h2 : Log.price.1.unit B.N 0 ≤ Log.price.1.unit (2 * n ^ e + 2) 0 := unit_le _ h.room le_rfl
  have h3 : dealP B.K (P₂.unit m 0) ≤ dealP K (P₂.unit (termsC n K) 0) := by unfold dealP; gcongr
  have h5 : P₅.unit B.W.n B.κ' ≤ P₅.unit n (readC P n K) := unit_le _ h.size.le k'
  have h6 : P₆.unit B.W.n B.κ' ≤ P₆.unit n (readC P n K) := unit_le _ h.size.le k'
  have h7 : (B.K + 1) * (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) ≤ (K + 1) * (P₅.unit n (readC P n K) + P₆.unit n (readC P n K) + 3 * P₂.unit n 0 + 3 * Log.price.1.unit (2 * n ^ e + 2) 0 + 4) := by
    have h4 : P₂.unit B.W.n 0 ≤ P₂.unit n 0 := unit_le _ h.size.le le_rfl
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold Lab.setC callC
  omega

end RangeLIS.Curve.Quest
