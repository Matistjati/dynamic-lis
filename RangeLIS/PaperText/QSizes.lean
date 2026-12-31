import RangeLIS.BelowHalf.FrameDefs

/-!
# The sizes, for `S` as a free number

The algorithm of paper 2 with `S` and `R` as two independent sizes.  Only `S` is given.  From `n` and `S`:

| here | text | |
|---|---|---|
| `sizeR n S` | `R = ⌈n/S²⌉` | how many pieces of `S²` slots or points there are |
| `sizeE n S` | `E = ⌈n/S⌉` | events of an epoch |
| `sizeH n S` | `H = S R²` | scale `V` of the outer partition; its cutoff is `P = S²` |
| `sizeG n S` | `G = min(⌊S/2⌋, R³)` | events between two `Save` |
| `sizeA n S` | `R⁴ + √(n/S)` | the price of a query, without logarithms |

* `Fit n S`: what is asked of the given number: `2 ≤ S ≤ n` and `n³ ≤ S⁷` (that is `S ≥ n^(3/7)`).  `Fit.of`: `2 ≤ S` follows from the others for `n ≥ 2`.
* **`Sized`**: the ONE list of inequalities between the sizes.  **`sized : Fit n S → Sized n S`**: they hold for every such pair, small `n` included.  Proofs of the parts should use only `Sized`.
* `envQ`: the `Env` of the library is used as it is, so that `TermOps`, `epochOps`, `pushF`, `askF` can be used.  **Its field `R` holds the number `S` of the text, its field `S` holds `H`, its field `P` holds `S²`.**  A program of a term gets `S` as `env.R`, and
  `R`, `G` as `sizeR env.n env.R`, `sizeG env.n env.R` (a few operations with numbers).

For `S = R⁴` these are the sizes of paper 2; for `S ≥ √n` we have `R = 1`, and the outer partition is one leaf (`lem:one-level`).
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf.Frame (Env)

def sizeR (n S : ℕ) : ℕ := (n + (S * S - 1)) / (S * S)
def sizeE (n S : ℕ) : ℕ := (n + (S - 1)) / S
def sizeH (n S : ℕ) : ℕ := S * (sizeR n S * sizeR n S)
def sizeG (n S : ℕ) : ℕ := min (S / 2) (sizeR n S * sizeR n S * sizeR n S)
def sizeA (n S : ℕ) : ℕ := sizeR n S * sizeR n S * (sizeR n S * sizeR n S) + Nat.sqrt (n / S)

/-- The parameters of all operations.  The field `R` of the library's `Env` holds `S`, its field `S` holds `H`, and `P = S²`. -/
def envQ (n S X : ℕ) (ws : List ℕ) : Env := ⟨n, S, X, ws, 256, sizeH n S, S * S, sizeE n S⟩

/-- **What is asked of `S`**: `n^(3/7) ≤ S ≤ n`, and `S ≥ 2`. -/
structure Fit (n S : ℕ) : Prop where
  two : 2 ≤ S
  le : S ≤ n
  pow : n ^ 3 ≤ S ^ 7

/-- For `n ≥ 2` the second condition is not a restriction. -/
theorem Fit.of {n S : ℕ} (hn : 2 ≤ n) (h : S ≤ n) (p : n ^ 3 ≤ S ^ 7) : Fit n S := by
  refine ⟨?_, h, p⟩
  by_contra hS
  have h8 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have : S ^ 7 ≤ 1 ^ 7 := Nat.pow_le_pow_left (by omega) 7
  omega

/-- **All conditions on the sizes.** -/
structure Sized (n S : ℕ) : Prop where
  S_two : 2 ≤ S
  S_le : S ≤ n
  R_one : 1 ≤ sizeR n S
  /-- `R` pieces of length `S²` cover `n`.  There are `X ≤ 12n` slots, so at most `12R` pieces of `S²` slots; but the library's coordinates are doubled (`wide f = 2 * f.length ≤ 24n`), so a cut of `(0, wide f]` into pieces of length `S²` has up to `24R` pieces -/
  wide : n ≤ sizeR n S * S ^ 2
  /-- `R` is not larger than it has to be -/
  tight : sizeR n S * S ^ 2 ≤ n + S ^ 2
  R_cube : sizeR n S ^ 3 ≤ 8 * S
  H_eq : sizeH n S = S * sizeR n S ^ 2
  H_pos : 1 ≤ sizeH n S
  G_one : 1 ≤ sizeG n S
  /-- no forward piece gets too old between two `Save` -/
  G_half : 2 * sizeG n S ≤ S
  /-- a `Save` takes `HR` steps, `O(S)` for each of the `G` events before it -/
  save : sizeH n S * sizeR n S ≤ 24 * (S * sizeG n S)
  /-- the first `Save` of a rectangle -/
  first : sizeH n S * sizeR n S ≤ 8 * S ^ 2
  E_one : 1 ≤ sizeE n S
  /-- a new epoch takes `n` steps, `S` for each of the `E` events before it -/
  epoch : n ≤ S * sizeE n S
  epoch' : S * sizeE n S ≤ 2 * n
  /-- "the epoch is not longer than the scale": the certificates of the outer rectangles hold during the epoch -/
  E_le_H : sizeE n S ≤ sizeH n S
  /-- a leaf has at most `2S²` points during the epoch -/
  E_le_P : sizeE n S ≤ S ^ 2
  /-- a layer of an outer high rectangle (`k` pivots, at most `n/H`) has at most `S/R` pivots -/
  pivots : ∀ k m, k * sizeH n S ≤ m → m ≤ n → k * sizeR n S ≤ S
  /-- `LowQuery` -/
  low : sizeG n S * sizeR n S ≤ sizeA n S
  root : Nat.sqrt (n / S) ≤ sizeA n S
  A_two : 2 ≤ sizeA n S

theorem sizeR_eq (n S : ℕ) : sizeR n S = (n + (S ^ 2 - 1)) / S ^ 2 := by unfold sizeR; rw [pow_two]

/-- **The conditions can be satisfied**: they hold for every `n` and every `S` with `Fit n S`. -/
theorem sized {n S : ℕ} (h : Fit n S) : Sized n S := by
  obtain ⟨S2, Sn, hp⟩ := h
  have S0 : 0 < S := by omega
  have P0 : 0 < S ^ 2 := by positivity
  set R := sizeR n S with hR
  have rd : R = (n + (S ^ 2 - 1)) / S ^ 2 := sizeR_eq n S
  have w1 : n ≤ R * S ^ 2 := by
    have := Nat.lt_div_mul_add (a := n + (S ^ 2 - 1)) P0
    rw [← rd] at this; omega
  have w2 : R * S ^ 2 ≤ n + (S ^ 2 - 1) := by rw [rd]; exact Nat.div_mul_le_self _ _
  have R1 : 1 ≤ R := by
    by_contra h0
    have : R = 0 := by omega
    rw [this] at w1; omega
  have cube : R ^ 3 ≤ 8 * S := by
    obtain ⟨r, hr⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
    rcases Nat.eq_zero_or_pos r with r0 | r0
    · rw [hr, r0]; omega
    have lt : r * S ^ 2 < n := by rw [hr, Nat.add_mul, Nat.one_mul] at w2; omega
    have c1 : r ^ 3 * S ^ 6 < S ^ 7 := by
      calc r ^ 3 * S ^ 6 = (r * S ^ 2) ^ 3 := by ring
        _ < n ^ 3 := Nat.pow_lt_pow_left lt (by norm_num)
        _ ≤ _ := hp
    have c2 : r ^ 3 < S := by
      have : r ^ 3 * S ^ 6 < S * S ^ 6 := c1.trans_eq (by ring)
      exact Nat.lt_of_mul_lt_mul_right this
    calc R ^ 3 ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * r ^ 3 := by ring
      _ ≤ _ := by omega
  have He : sizeH n S = S * R ^ 2 := by unfold sizeH; rw [← hR, pow_two]
  have Ge : sizeG n S = min (S / 2) (R ^ 3) := by unfold sizeG; rw [← hR]; congr 1; ring
  have Ae : sizeA n S = R ^ 4 + Nat.sqrt (n / S) := by unfold sizeA; rw [← hR]; congr 1; ring
  have R3 : 1 ≤ R ^ 3 := Nat.one_le_pow _ _ R1
  have G24 : R ^ 3 ≤ 24 * sizeG n S := by rw [Ge]; omega
  have E1 : n ≤ S * sizeE n S := by
    have := Nat.lt_div_mul_add (a := n + (S - 1)) S0
    unfold sizeE; rw [Nat.mul_comm S]; omega
  have E2 : S * sizeE n S ≤ n + (S - 1) := by unfold sizeE; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have E3 : sizeE n S ≤ R * S := by
    have : S * sizeE n S < S * (R * S + 1) := by
      calc _ ≤ n + (S - 1) := E2
        _ < R * S ^ 2 + S := by omega
        _ = _ := by ring
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left this)
  have nS : n ≤ S ^ 3 := by
    by_contra hh
    have a1 : (S ^ 3) ^ 3 < n ^ 3 := Nat.pow_lt_pow_left (not_le.1 hh) (by norm_num)
    have a2 : S ^ 7 ≤ (S ^ 3) ^ 3 := by rw [← pow_mul]; exact Nat.pow_le_pow_right S0 (by norm_num)
    omega
  have R12 : R ≤ R ^ 2 := Nat.le_self_pow (by norm_num) R
  exact {
    S_two := S2
    S_le := Sn
    R_one := R1
    wide := w1
    tight := w2.trans (by omega)
    R_cube := cube
    H_eq := He
    H_pos := by rw [He]; exact Nat.mul_pos S0 (by positivity)
    G_one := by rw [Ge]; omega
    G_half := by rw [Ge]; omega
    save := by
      rw [He]
      calc S * R ^ 2 * R = S * R ^ 3 := by ring
        _ ≤ S * (24 * sizeG n S) := Nat.mul_le_mul_left _ G24
        _ = _ := by ring
    first := by
      rw [He]
      calc S * R ^ 2 * R = S * R ^ 3 := by ring
        _ ≤ S * (8 * S) := Nat.mul_le_mul_left _ cube
        _ = _ := by ring
    E_one := by
      by_contra h0
      have : sizeE n S = 0 := by omega
      rw [this] at E1; omega
    epoch := E1
    epoch' := by omega
    E_le_H := by rw [He, Nat.mul_comm S]; exact E3.trans (Nat.mul_le_mul_right _ R12)
    E_le_P := by
      have : S * sizeE n S < S * (S ^ 2 + 1) := by
        calc _ ≤ n + (S - 1) := E2
          _ < S ^ 3 + S := by omega
          _ = _ := by ring
      exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left this)
    pivots := fun k m h1 h2 => by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos S0 R1)
      calc S * R * (k * R) = k * (S * R ^ 2) := by ring
        _ ≤ n := by rw [← He]; exact h1.trans h2
        _ ≤ R * S ^ 2 := w1
        _ = _ := by ring
    low := by
      rw [Ae, Ge]
      calc min (S / 2) (R ^ 3) * R ≤ R ^ 3 * R := Nat.mul_le_mul_right _ (min_le_right _ _)
        _ = R ^ 4 := by ring
        _ ≤ _ := Nat.le_add_right _ _
    root := by rw [Ae]; exact Nat.le_add_left _ _
    A_two := by
      rw [Ae]
      have a1 : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ R1
      have a2 : 1 ≤ Nat.sqrt (n / S) := Nat.sqrt_pos.2 (Nat.div_pos Sn S0)
      omega }

end RangeLIS.PaperText.Below.Trade
