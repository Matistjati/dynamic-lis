import RangeLIS.Curve.BStory

/-!
# B4: sums and products of prices

**Paper:** `lem:small`, `lem:small-lists`.

`Slight f`: `f q ≲ 1`, one price with a fixed power of the number of bins and of draws, for all triangles.  Closed under sums, products and powers, so that the contracts can be added up.
`far`: a price for polynomially many things is a price.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (perNode)

/-- **`f ≲ 1`.** -/
def Slight (f : Site → ℕ) : Prop := ∃ (P : Price) (k : ℕ), ∀ q : Site, q.Good → f q ≤ q.unit P k

theorem Site.Good.wide {q : Site} (hq : q.Good) : 1 ≤ q.M * (q.ws.length + 1) := Nat.mul_pos (by have := hq.bins.1; omega) (Nat.succ_pos _)

namespace Slight

variable {f g : Site → ℕ}

theorem le (h : Slight g) (hf : ∀ q : Site, q.Good → f q ≤ g q) : Slight f := let ⟨P, k, H⟩ := h; ⟨P, k, fun q hq => (hf q hq).trans (H q hq)⟩

theorem unit (P : Price) (k : ℕ) : Slight fun q => q.unit P k := ⟨P, k, fun _ _ => le_rfl⟩

theorem price (P : Price) : Slight fun q => P.unit q.n 0 := ⟨P, 0, fun q _ => by unfold Site.unit; rw [pow_zero, Nat.mul_one]⟩

theorem const (c : ℕ) : Slight fun _ => c := by
  obtain ⟨P, h⟩ : Cheap fun _ _ => c := by cheap
  exact (price P).le fun q _ => h q.n 0

theorem log : Slight fun q => lg q.n := by
  obtain ⟨P, h⟩ : Cheap fun n _ => lg n := by cheap
  exact (price P).le fun q _ => h q.n 0

theorem wide : Slight fun q => q.M * (q.ws.length + 1) := by
  obtain ⟨P, h⟩ : Cheap fun _ _ => 1 := by cheap
  exact ⟨P, 1, fun q _ => by unfold Site.unit; rw [pow_one]; exact Nat.le_mul_of_pos_left _ (h q.n 0)⟩

theorem bins : Slight fun q => q.M := wide.le fun _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem draws : Slight fun q => q.ws.length := wide.le fun q hq => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by have := hq.bins.1; omega))

theorem add (hf : Slight f) (hg : Slight g) : Slight fun q => f q + g q := by
  obtain ⟨P, k, h⟩ := hf
  obtain ⟨Q, m, h'⟩ := hg
  obtain ⟨R, hR⟩ : Cheap fun n _ => P.unit n 0 + Q.unit n 0 := by cheap
  refine ⟨R, k + m, fun q hq => ?_⟩
  have w := hq.wide
  have a := h q hq; have b := h' q hq
  unfold Site.unit at *
  calc f q + g q ≤ P.unit q.n 0 * (q.M * (q.ws.length + 1)) ^ (k + m) + Q.unit q.n 0 * (q.M * (q.ws.length + 1)) ^ (k + m) :=
        Nat.add_le_add (a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w (Nat.le_add_right _ _)))) (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w (Nat.le_add_left _ _))))
    _ = (P.unit q.n 0 + Q.unit q.n 0) * (q.M * (q.ws.length + 1)) ^ (k + m) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (hR q.n 0)

theorem mul (hf : Slight f) (hg : Slight g) : Slight fun q => f q * g q := by
  obtain ⟨P, k, h⟩ := hf
  obtain ⟨Q, m, h'⟩ := hg
  obtain ⟨R, hR⟩ : Cheap fun n _ => P.unit n 0 * Q.unit n 0 := by cheap
  refine ⟨R, k + m, fun q hq => ?_⟩
  have a := h q hq; have b := h' q hq
  unfold Site.unit at *
  calc f q * g q ≤ (P.unit q.n 0 * (q.M * (q.ws.length + 1)) ^ k) * (Q.unit q.n 0 * (q.M * (q.ws.length + 1)) ^ m) := Nat.mul_le_mul a b
    _ = (P.unit q.n 0 * Q.unit q.n 0) * (q.M * (q.ws.length + 1)) ^ (k + m) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (hR q.n 0)

theorem pow (hf : Slight f) : ∀ m : ℕ, Slight fun q => f q ^ m
  | 0 => (const 1).le fun q _ => by rw [pow_zero]
  | m + 1 => ((hf.pow m).mul hf).le fun q _ => by rw [pow_succ]

/-- The most terms of one crossing. -/
theorem many : Slight fun q => q.many := (((bins.mul (log.add (const 1))).pow 2).add (const 1)).le fun _ _ => le_rfl

end Slight

/-! ### Polynomially many things -/

theorem lg_far {n N : ℕ} (h : N ≤ (n + 2) ^ 8) : lg N ≤ 9 * lg n := by
  have h1 : N + 2 ≤ (n + 2) ^ 9 := by
    have : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have e : (n + 2) ^ 9 = (n + 2) ^ 8 * (n + 2) := pow_succ _ _
    rw [e]; nlinarith
  have h2 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h3 : N + 2 < 2 ^ (9 * (Nat.log 2 (n + 2) + 1)) := by
    calc N + 2 ≤ (n + 2) ^ 9 := h1
      _ < (2 ^ (Nat.log 2 (n + 2) + 1)) ^ 9 := Nat.pow_lt_pow_left h2 (by decide)
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have h4 := Nat.log_lt_of_lt_pow (by omega) h3
  change Nat.log 2 (N + 2) + 1 ≤ 9 * (Nat.log 2 (n + 2) + 1)
  omega

/-- A price for polynomially many things. -/
def far (P : Price) : {Q : Price // ∀ n N, N ≤ (n + 2) ^ 8 → P.unit N 0 ≤ Q.unit n 0} := by
  refine ⟨⟨P.c * 9 ^ P.e, P.e⟩, fun n N h => ?_⟩
  unfold Price.unit
  have a : lg N ^ P.e ≤ 9 ^ P.e * lg n ^ P.e := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (lg_far h) _
  calc _ ≤ P.c * (9 ^ P.e * lg n ^ P.e) * (0 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = _ := by ring

end RangeLIS.Curve.Little
