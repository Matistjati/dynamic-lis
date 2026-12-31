module

public import RangeLIS.Corridor.SizeClosed

/-!
# The list of all stored numbers of the deterministic range-LIS program, and polynomially many assignments

A part of a larger file of the development: only what the theorems and tests of this project use, `stored_poly`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor.Sizes

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg

variable {B X P G C : ℕ}

/-! ### What `stored_bits` needs, and what follows for polynomially many assignments -/

/-- **`O(log n)` bits for every polynomial number of assignments** and polynomial positions and periods, with any exponent `c`: from `stored_in`. `stored_bits` alone allows about `(n + 2) ^ 150` assignments. -/
theorem stored_poly (c : ℕ) (a₀ : Arr) {n E : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) (hE' : E ≤ (n + 2) ^ c) {per : ℕ → Steps ℕ} (hp : (per n).val = E) (ops : List (ℕ × Option ℤ))
    (hX : ∀ o ∈ ops, o.1 ≤ (n + 2) ^ c) (hs : ops.length ≤ (n + 2) ^ c) :
    let M := 2 ^ ((153 + c) * lg n)
    Words.state M M M M M (Worst.run corridor per (Worst.phiS 149) a₀ ops) := by
  intro M
  have a1 := lt_two_pow_lg n
  have a2 := two_le_lg n
  have a3 := phi_le 149 n
  have hN : n + 2 ≤ 2 ^ lg n := by omega
  have hc : (n + 2) ^ c ≤ (2 ^ lg n) ^ c := Nat.pow_le_pow_left hN c
  have e : M = (2 ^ lg n) ^ 4 * 2 ^ (149 * lg n) * (2 ^ lg n) ^ c := by
    simp only [M, ← pow_mul, ← pow_add]; congr 1; ring
  have h4 : 4 ≤ 2 ^ lg n := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) a2
  have hF : 4 ≤ 2 ^ (149 * lg n) := h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ lg n = N at *
  generalize 2 ^ (149 * lg n) = R at *
  generalize N ^ c = Q at *
  have hQ : 1 ≤ Q := hE.trans (hE'.trans hc)
  have m0 : N ^ 4 * R * Q = N * (N * (N * (N * (R * Q)))) := by ring
  have RQ : R ≤ R * Q := Nat.le_mul_of_pos_right _ hQ
  have RQ' : 4 * Q ≤ R * Q := Nat.mul_le_mul_right _ hF
  have s1 : 4 * (R * Q) ≤ N * (R * Q) := Nat.mul_le_mul_right _ h4
  have s2 : 4 * (N * (R * Q)) ≤ N * (N * (R * Q)) := Nat.mul_le_mul_right _ h4
  have s3 : 4 * (N * (N * (R * Q))) ≤ N * (N * (N * (R * Q))) := Nat.mul_le_mul_right _ h4
  have s4 : 4 * (N * (N * (N * (R * Q)))) ≤ M := by rw [e, m0]; exact Nat.mul_le_mul_right _ h4
  have t1 : N ≤ N * (R * Q) := Nat.le_mul_of_pos_right _ (by omega)
  have t2 : N * R ≤ N * (R * Q) := Nat.mul_le_mul_left _ RQ
  have t3 : (n + 1) * (Phi 149 n + 2) ≤ N * (R + 2) := Nat.mul_le_mul (by omega) (Nat.add_le_add_right a3 2)
  have t4 : N * (R + 2) = N * R + 2 * N := by ring
  have h5 := Worst.stored_in a₀ hn hE hp (B := M) (P := M) (C := M) (X := M) (by omega) (by omega) (by omega) ops (fun o ho => (hX o ho).trans (by omega))
  have h6 : ops.length / E + 2 ≤ M := by have := Nat.div_le_self ops.length E; omega
  exact ⟨h5.1, ⟨h5.2.1.1, h5.2.1.2.1, fun s hs => (h5.2.1.2.2.1 s hs).trans h6, h5.2.1.2.2.2.trans h6⟩, h5.2.2⟩

end RangeLIS.Corridor.Sizes
