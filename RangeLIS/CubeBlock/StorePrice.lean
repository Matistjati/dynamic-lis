module

public import RangeLIS.CubeOuter.Spec

/-!
# Computing with prices

For all parts of the cube proof; imported by `StoreUnit.lean`. Everything is in the namespace `DynLIS.CubeBlock.K3`.

A bound has the form `P.unit n κ = c · lg n ^ e · (κ + 1)` with any constants. `Cheap f` is a price with a proof that it bounds `f n κ`. It is data,
not a statement `∃ P, …`, so that the final exponent can be computed (`cube_good_e` in `CubeOuter/Final.lean`).
Sums, products and compositions of cheap functions are cheap, so a contract is proved in two steps: bound the cost of each program by an
expression in `n` and `κ` (`omega`, `gcongr`), then get the price of the expression from the tactic `cheap`:

    obtain ⟨P, hP⟩ : Cheap fun n κ => 3 * lg n * (P₁.unit n κ + 2) + P₂.unit n (P₁.unit n κ) := by cheap

One price for several bounds: take the sum, or `Cheap.both`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K3

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps

/-! ### The logarithm -/

theorem two_le_lg (n : ℕ) : 2 ≤ lg n := by
  have : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  unfold lg; omega

theorem one_le_lg (n : ℕ) : 1 ≤ lg n := (two_le_lg n).trans' (by norm_num)

theorem lg_mono {n m : ℕ} (h : n ≤ m) : lg n ≤ lg m := by
  have : Nat.log 2 (n + 2) ≤ Nat.log 2 (m + 2) := Nat.log_mono_right (by omega)
  unfold lg; omega

theorem lt_two_pow_lg (n : ℕ) : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _

theorem lg_le_of_lt {n k : ℕ} (h : n + 2 < 2 ^ k) : lg n ≤ k := Nat.log_lt_of_lt_pow (by omega) h

theorem lg_pow_le (n a : ℕ) : lg (n ^ a) ≤ (a + 1) * lg n := by
  apply lg_le_of_lt
  have h1 : n ^ a ≤ 2 ^ (a * lg n) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by have := lt_two_pow_lg n; omega) a
  have h2 : 4 ≤ 2 ^ lg n := Nat.pow_le_pow_right (n := 2) (by norm_num) (two_le_lg n)
  have h3 : 1 ≤ 2 ^ (a * lg n) := Nat.one_le_two_pow
  rw [add_mul, one_mul, pow_add]
  nlinarith

theorem lg_affine_le (a b n : ℕ) : lg (a * n + b) ≤ lg (a + b) + lg n := by
  apply lg_le_of_lt
  have h1 := lt_two_pow_lg (a + b)
  have h2 := lt_two_pow_lg n
  rw [pow_add]
  calc a * n + b + 2 ≤ (a + b + 2) * (n + 2) := by nlinarith [Nat.zero_le (b * n)]
    _ < _ := Nat.mul_lt_mul'' h1 h2

/-- Sizes that are polynomial in `n` cost a constant factor in the logarithm. -/
theorem lg_poly_le {a b c n m : ℕ} (h : m ≤ a * n ^ b + c) : lg m ≤ (lg (a + c) + b + 1) * lg n := by
  have h1 := (lg_mono h).trans (lg_affine_le a c (n ^ b))
  have h2 := lg_pow_le n b
  have h3 : lg (a + c) ≤ lg (a + c) * lg n := Nat.le_mul_of_pos_right _ (one_le_lg n)
  calc lg m ≤ lg (a + c) * lg n + (b + 1) * lg n := by omega
    _ = _ := by ring

theorem one_le_lg_pow (n e : ℕ) : 1 ≤ lg n ^ e := Nat.one_le_pow _ _ (one_le_lg n)

theorem lg_pow_mono (n : ℕ) {e e' : ℕ} (h : e ≤ e') : lg n ^ e ≤ lg n ^ e' := Nat.pow_le_pow_right (one_le_lg n) h

/-! ### Prices -/

theorem unit_mono (P : Price) {n m κ κ' : ℕ} (hn : n ≤ m) (hκ : κ ≤ κ') : P.unit n κ ≤ P.unit m κ' := by
  have := lg_mono hn
  unfold Price.unit; gcongr

theorem unit_mono_left (P : Price) {n m : ℕ} (κ : ℕ) (hn : n ≤ m) : P.unit n κ ≤ P.unit m κ := unit_mono P hn le_rfl

theorem unit_mono_right (P : Price) (n : ℕ) {κ κ' : ℕ} (hκ : κ ≤ κ') : P.unit n κ ≤ P.unit n κ' := unit_mono P le_rfl hκ

theorem unit_zero_le (P : Price) (n κ : ℕ) : P.unit n 0 ≤ P.unit n κ := unit_mono_right P n (Nat.zero_le κ)

theorem unit_eq (P : Price) (n κ : ℕ) : P.unit n κ = P.unit n 0 * (κ + 1) := by simp [Price.unit]

def exists_const (c : ℕ) : {P : Price // ∀ n κ, c ≤ P.unit n κ} :=
  ⟨⟨c, 0⟩, fun n κ => by simp only [Price.unit, pow_zero, mul_one]; exact Nat.le_mul_of_pos_right _ (by omega)⟩

/-- The exponent is the **maximum**: with the sum, the final exponent would be 336 492 in place of 46. -/
def exists_add (P₁ P₂ : Price) : {P : Price // ∀ n κ, P₁.unit n κ + P₂.unit n κ ≤ P.unit n κ} := by
  refine ⟨⟨P₁.c + P₂.c, max P₁.e P₂.e⟩, fun n κ => ?_⟩
  have h1 := lg_pow_mono n (Nat.le_max_left P₁.e P₂.e)
  have h2 := lg_pow_mono n (Nat.le_max_right P₁.e P₂.e)
  unfold Price.unit
  rw [add_mul, add_mul]; gcongr

/-- Only one factor may contain `κ`. -/
def exists_mul (P₁ P₂ : Price) : {P : Price // ∀ n κ, P₁.unit n κ * P₂.unit n 0 ≤ P.unit n κ} :=
  ⟨⟨P₁.c * P₂.c, P₁.e + P₂.e⟩, fun n κ => le_of_eq (by unfold Price.unit; rw [pow_add]; ring)⟩

/-- One reading costs a price itself. -/
def exists_comp (P₁ P₂ : Price) : {P : Price // ∀ n κ, P₁.unit n (P₂.unit n κ) ≤ P.unit n κ} := by
  refine ⟨⟨P₁.c * (P₂.c + 1), P₁.e + P₂.e⟩, fun n κ => ?_⟩
  have h : 1 ≤ lg n ^ P₂.e * (κ + 1) := Nat.mul_pos (one_le_lg_pow n _) (by omega)
  unfold Price.unit
  calc P₁.c * lg n ^ P₁.e * (P₂.c * lg n ^ P₂.e * (κ + 1) + 1)
      ≤ P₁.c * lg n ^ P₁.e * (P₂.c * lg n ^ P₂.e * (κ + 1) + lg n ^ P₂.e * (κ + 1)) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- A price at a size `m` that is polynomial in `n`. -/
def exists_poly (P₁ : Price) (a b c : ℕ) : {P : Price // ∀ n m κ, m ≤ a * n ^ b + c → P₁.unit m κ ≤ P.unit n κ} := by
  refine ⟨⟨P₁.c * (lg (a + c) + b + 1) ^ P₁.e, P₁.e⟩, fun n m κ h => ?_⟩
  unfold Price.unit
  calc P₁.c * lg m ^ P₁.e * (κ + 1) ≤ P₁.c * ((lg (a + c) + b + 1) * lg n) ^ P₁.e * (κ + 1) := by
        have := lg_poly_le h; gcongr
    _ = _ := by rw [mul_pow]; ring

/-! ### Expressions bounded by a price -/

/-- A price such that `f n κ` is at most one unit. -/
def Cheap (f : ℕ → ℕ → ℕ) : Type := {P : Price // ∀ n κ, f n κ ≤ P.unit n κ}

namespace Cheap

variable {f g : ℕ → ℕ → ℕ}

def mono (hg : Cheap g) (h : ∀ n κ, f n κ ≤ g n κ) : Cheap f := let ⟨P, hP⟩ := hg; ⟨P, fun n κ => (h n κ).trans (hP n κ)⟩

def const (c : ℕ) : Cheap fun _ _ => c := exists_const c

def kappa : Cheap fun _ κ => κ := ⟨⟨1, 0⟩, fun n κ => by simp [Price.unit]⟩

def lg : Cheap fun n _ => lg n :=
  ⟨⟨1, 1⟩, fun n κ => by simp only [Price.unit, pow_one, one_mul]; exact Nat.le_mul_of_pos_right _ (by omega)⟩

def add (hf : Cheap f) (hg : Cheap g) : Cheap fun n κ => f n κ + g n κ := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg; obtain ⟨R, hR⟩ := exists_add P Q
  exact ⟨R, fun n κ => (Nat.add_le_add (hP n κ) (hQ n κ)).trans (hR n κ)⟩

def mul {g : ℕ → ℕ} (hf : Cheap f) (hg : Cheap fun n _ => g n) : Cheap fun n κ => f n κ * g n := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg; obtain ⟨R, hR⟩ := exists_mul P Q
  exact ⟨R, fun n κ => (Nat.mul_le_mul (hP n κ) (hQ n 0)).trans (hR n κ)⟩

def mul' {f : ℕ → ℕ} (hf : Cheap fun n _ => f n) (hg : Cheap g) : Cheap fun n κ => f n * g n κ :=
  (mul hg hf).mono fun _ _ => le_of_eq (Nat.mul_comm _ _)

def pow {f : ℕ → ℕ} (hf : Cheap fun n _ => f n) : (k : ℕ) → Cheap fun n _ => f n ^ k
  | 0 => (const 1).mono fun _ _ => le_of_eq (pow_zero _)
  | k + 1 => (mul (pow hf k) hf).mono fun _ _ => le_of_eq (pow_succ _ _)

/-- Composition in `κ`. -/
def comp (hf : Cheap f) (hg : Cheap g) : Cheap fun n κ => f n (g n κ) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg; obtain ⟨R, hR⟩ := exists_comp P Q
  exact ⟨R, fun n κ => ((hP n _).trans (unit_mono_right P n (hQ n κ))).trans (hR n κ)⟩

def price (P : Price) : Cheap P.unit := ⟨P, fun _ _ => le_rfl⟩

/-- Covers `P.unit n κ`, `P.unit n 0` and `P.unit n (Q.unit n κ)`. -/
def unit (P : Price) (hg : Cheap g) : Cheap fun n κ => P.unit n (g n κ) := comp (price P) hg

def max (hf : Cheap f) (hg : Cheap g) : Cheap fun n κ => max (f n κ) (g n κ) :=
  (hf.add hg).mono fun _ _ => Nat.max_le.2 ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- A larger size, polynomial in `n`. -/
def poly (hf : Cheap f) (a b c : ℕ) : {P : Price // ∀ n m κ, m ≤ a * n ^ b + c → f m κ ≤ P.unit n κ} := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨R, hR⟩ := exists_poly P a b c
  exact ⟨R, fun n m κ h => (hP m κ).trans (hR n m κ h)⟩

def at_affine (hf : Cheap f) (a b : ℕ) : Cheap fun n κ => f (a * n + b) κ := by
  obtain ⟨P, hP⟩ := hf.poly a 1 b
  exact ⟨P, fun n κ => hP n _ κ (by simp)⟩

def lg_affine (a b : ℕ) : Cheap fun n _ => CubeOuter.lg (a * n + b) := lg.at_affine a b

def lg_mul (a : ℕ) : Cheap fun n _ => CubeOuter.lg (a * n) := lg.at_affine a 0

/-- A price at the size `a n + b`. -/
def unit_affine (P : Price) (a b : ℕ) (hg : Cheap g) : Cheap fun n κ => P.unit (a * n + b) (g n κ) :=
  comp (f := fun n κ => P.unit (a * n + b) κ) ((price P).at_affine a b) hg

def unit_mul (P : Price) (a : ℕ) (hg : Cheap g) : Cheap fun n κ => P.unit (a * n) (g n κ) := unit_affine P a 0 hg

/-- One price for two bounds. -/
def both (hf : Cheap f) (hg : Cheap g) : {P : Price // ∀ n κ, f n κ ≤ P.unit n κ ∧ g n κ ≤ P.unit n κ} := by
  obtain ⟨P, hP⟩ := hf.add hg
  exact ⟨P, fun n κ => ⟨(Nat.le_add_right _ _).trans (hP n κ), (Nat.le_add_left _ _).trans (hP n κ)⟩⟩

end Cheap

/-- Proves `Cheap f` for sums, products, powers, maxima and compositions of constants, `κ`, `lg` and prices, both also at the sizes `a * n` and
`a * n + b`. In a product only one factor may contain `κ`. -/
macro "cheap" : tactic => `(tactic| repeat with_reducible first
  | assumption | exact Cheap.const _ | exact Cheap.kappa | exact Cheap.lg | exact Cheap.price _ | exact Cheap.lg_mul _ | exact Cheap.lg_affine _ _
  | refine Cheap.unit _ ?_ | refine Cheap.unit_mul _ _ ?_ | refine Cheap.unit_affine _ _ _ ?_
  | refine Cheap.add ?_ ?_ | refine Cheap.mul ?_ ?_ | refine Cheap.mul' ?_ ?_ | refine Cheap.pow ?_ _ | refine Cheap.max ?_ ?_)

example (P₁ P₂ : Price) : Cheap fun n κ => 3 * lg n * (P₁.unit n κ + 2) + P₂.unit n (P₁.unit n κ) * (lg n + 1) ^ 2 + P₁.unit n 0 := by
  cheap

example (P₁ : Price) : Cheap fun n κ => lg (2 * n) * (P₁.unit (2 * n + 1) κ + 1) + P₁.unit (2 * n) (κ + 1) := by cheap

end DynLIS.CubeBlock.K3
