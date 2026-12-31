import RangeLIS.Short.ClaimsGroupStep
import RangeLIS.Short.CalcDone
import RangeLIS.Short.KindLow
import RangeLIS.Short.KindTurn

/-!
# Short proof, contract 9: the kinds of calculations, and thm:calc

**Paper:** `sec:calculation`, `sec:calc-helper`, `lem:artificial`, `lem:family`.

| words of the text | here |
|---|---|
| "a leg calculation …"; "a low calculation …"; "The vertices `(a,x)` … are not an antichain, so this is not a leg calculation. But it is a calculation in the sense of def:calculation" | `leg_calc_ok`, `low_calc_ok`, `trans_calc_ok` |
| "By lem:artificial the last profiles are the scores that we want" | second part of each |
| "The profile `F^{f_i}_i` behind the first group is a leg inside of this group" | third part of `leg_calc_ok` |
| "So the helper of the first legs is that of a leg calculation in the turned grid", "`d_τ` is a profile with a single source in the turned grid" | `turn_first`, `turn_divider` |
| **thm:calc** | program `calcScreen`, theorem `thm_calc` |

`thm_calc` in the numbers of the contracts: helpers with `≤ cφ e` flags and the price `cρ e` for `e` events, and the time `κ` for each element of a list.  Then `C ≲ (t + cφ) k`, and the price `≲ (κ t (t + cφ) + cρ) k`: the parts are asked with `≲ t (1 + C)` elements after lem:compress.  With `t ≤ 2 g`, `κ = K`, `cφ = K g`, `cρ = K² g²` this is `K' g k` and `K'² g² k` with `K' = K L^κ` (`calc_fits`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (Screen Path full legFirst legSecond)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)

/-! ### Three kinds -/

/-- **A leg calculation is a calculation**; its last profiles are the legs; its starting legs are legs of the groups. -/
theorem leg_calc_ok {b now : ℕ} {W : Truth} {I : Place} {C : CalcData} {src : List PaperText.Below.Pt} {i₀ : ℤ} (hW : W.Ok b) (hI : I.Ok W) (h : I.D₀ ≤ now ∧ now ≤ W.es.length) (cuts : C.CutsOk I) (hs : Sources I src)
    (last : C.i₁ = i₀ + src.length - 1) (sorts : C.Sorts (source' src i₀) i₀) :
    (legCalc W I C (source' src i₀)).Ok W now ∧ (∀ D i z, (legCalc W I C (source' src i₀)).F D C.t i z = legsAt W I src i₀ D i z) ∧
      ∀ D, I.D₀ ≤ D → D ≤ now → ∀ f < C.t, ∀ i z, (C.newShape I (f + 1)).Feas i z → (legCalc W I C (source' src i₀)).F D (f + 1) i z = legSecond (ptsOf W (C.slab I (f + 1)) D) (C.cut (f + 1)) (source' src i₀) (Om W.n) i z := leg_calc hW hI h cuts hs last sorts

/-- **A low calculation is a calculation** (lem:family); `T(i, z) = F^t_i(z)` for `i ≤ μ ≤ z` (lem:artificial). -/
theorem low_calc_ok {b now : ℕ} {W : Truth} {I : Place} {C : CalcData} {μ : ℤ} (hW : W.Ok b) (hI : I.Ok W) (h : I.D₀ ≤ now ∧ now ≤ W.es.length) (cuts : C.CutsOk I) (hμ : I.d < μ ∧ μ ≤ I.e) (names : C.AllFirst I.d μ) :
    (lowCalc W I C μ).Ok W now ∧ ∀ D, I.D₀ ≤ D → D ≤ now → ∀ i z, I.d ≤ i → i ≤ μ → μ ≤ z → z ≤ I.e → (lowCalc W I C μ).F D C.t i z = transAt W I D i z := low_calc hW hI h cuts hμ names

/-- **The calculation of lem:fixed for a transfer**: here the names are not an antichain. -/
theorem trans_calc_ok {b now : ℕ} {W : Truth} {I : Place} {C : CalcData} (hW : W.Ok b) (hI : I.Ok W) (h : I.D₀ ≤ now ∧ now ≤ W.es.length) (cuts : C.CutsOk I) (names : C.AllFirst I.d I.e) :
    (transCalc W I C).Ok W now ∧ ∀ D i z, (transCalc W I C).F D C.t i z = transAt W I D i z := trans_calc hW hI h cuts names

/-! ### The turned grid -/

/-- **First legs are legs in the turned grid**: the pivot `(s, h)` becomes the vertex `(X - s, n - h)`, the site `x` the end `n - x`. -/
theorem turn_first {b D : ℕ} {W : Truth} {I : Place} {w : ℤ} {mk : ℤ → PaperText.Below.Pt} (hW : W.Ok b) (hI : I.Ok W) (hm : ∀ p, 1 ≤ p → p ≤ w → (I.a ≤ (mk p).1 ∧ (mk p).1 ≤ I.b) ∧ I.d ≤ (mk p).2 ∧ (mk p).2 ≤ I.e) :
    ∀ x p, I.d ≤ x → x ≤ I.e → 1 ≤ p → p ≤ w → legFirst (ptsOf W I D) I.a mk (Om W.n) x p = legSecond (ptsOf W (I.turn W) D) (I.turn W).b (fun q => (W.X - (mk q).1, W.n - (mk q).2)) (Om W.n) p (W.n - x) := turn_first' hW hI hm

/-- **The divider profile** is a leg with one source in the turned grid, for the part of the slab with heights in `(d, μ]`. -/
theorem turn_divider {b D : ℕ} {W : Truth} {I : Place} {μ : ℤ} (hW : W.Ok b) (hI : I.Ok W) (hμ : I.d < μ ∧ μ ≤ I.e) :
    let J : Place := (⟨I.g, I.a, I.b, I.d, μ, I.D₀⟩ : Place).turn W
    ∀ x, I.d ≤ x → x ≤ μ → dividerAt W I μ D x = legsAt W J [(J.a, J.d)] 0 D 0 (W.n - x) := turn_divider' hW hI hμ

/-! ### thm:calc -/

section
variable {τ : Type}

/-- **Program of thm:calc**: the helper of the last profiles, from the desk of the last save and the helpers of the parts.  `k`: the number of events since the save; if it is `0`, all changes are `0`. -/
def calcScreen (n : ℕ) (C : CalcData) (d e : ℤ) (K : Desk τ) (X : Parts) (k : ℕ) : Screen := Calcul.calcFull n C d e K X k

/-- **thm:calc (Calculation).**  "The change of the last profiles `F^t_i(z)` since the save has a helper with `C ≲ t k + Σ C_c` flags and the price `P ≲ t (k + C) + Σ P_c`." -/
theorem thm_calc (b a : ℕ) : ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    let k := (C.I.own W u D).length
    (calcScreen n C.toCalcData C.I.d C.I.e K X k).Good (C.shape C.I C.t) (fun i z => C.F D C.t i z - C.F u C.t i z) (L n ^ a' * κ) (L n ^ a' * ((C.t + cφ) * k)) (L n ^ a' * ((κ * (C.t * (C.t + cφ)) + cρ) * k)) := Calcul.calc_done b a
end

/-- **lem:recurrence in the numbers of the contracts** (for programs that count calls it is `Recur.lem_recurrence`). -/
theorem calc_fits (a : ℕ) : ∃ κ, ∀ n g t K k : ℕ, 1 ≤ K → 1 ≤ g → t ≤ 2 * g → let K' := K * L n ^ κ
    L n ^ a * K ≤ K' ∧ L n ^ a * ((t + K * g) * k) ≤ K' * g * k ∧ L n ^ a * ((K * (t * (t + K * g)) + K * K * g ^ 2) * k) ≤ K' * K' * g ^ 2 * k := by
  refine ⟨a + 2, fun n g t K k hK hg ht => ?_⟩
  have six := six_le n
  obtain ⟨A, hA⟩ : ∃ A, A = L n ^ a := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_pow _ _ (by omega)
  have e : K * L n ^ (a + 2) = K * A * L n ^ 2 := by rw [hA, pow_add]; ring
  have l2 : 7 ≤ L n ^ 2 := by nlinarith
  have tK : t ≤ 2 * (K * g) := ht.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hK))
  intro K'
  have hK' : 7 * (K * A) ≤ K' := by show _ ≤ K * L n ^ (a + 2); rw [e, Nat.mul_comm]; exact Nat.mul_le_mul_left _ l2
  rw [← hA]
  refine ⟨by nlinarith, ?_, ?_⟩
  · calc A * ((t + K * g) * k) ≤ A * ((3 * (K * g)) * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 3 * (K * A) * g * k := by ring
      _ ≤ _ := by gcongr; omega
  · calc A * ((K * (t * (t + K * g)) + K * K * g ^ 2) * k) ≤ A * ((K * ((2 * g) * (3 * (K * g))) + K * K * g ^ 2) * k) := by gcongr; omega
      _ = 7 * (K * A) * K * g ^ 2 * k := by ring
      _ ≤ K' * K' * g ^ 2 * k := by gcongr; nlinarith

end RangeLIS.Short
