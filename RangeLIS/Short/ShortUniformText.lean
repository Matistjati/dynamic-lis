import RangeLIS.Short.ShortUniformNums
import RangeLIS.Short.ShortUniformWrap
import RangeLIS.Short.ShortMore

/-!
# Short proof, numbers that the program computes, part 3: the program

**Paper:** the programs of `thm:below`, `thm:above-third` and Theorem 1.1 of paper 2.

* `UConsts`: the constants of the program, **natural numbers**; they depend on `a`, `ε`, `B` alone.
* `setupT N S n`: `n` and `S` are given; it decides which structure is used, and computes `g`, `⌈√(n/S)⌉`, `⌈n/S²⌉`, `lg^k n` and the limits.  `powerT`: `S = 2^⌊p ⌊log₂ n⌋/s⌋`.
* **`givenU O N S`**: the program of thm:below and thm:above-third, where `S` is an input.  **`curveU O N`**: the program of thm:main.  It is **one program for all `n`**: it gets the array and the random bits.  Both can be compiled (no `noncomputable`).
* `setup_low`, `setup_high`, `setup_scratch`: what is chosen; `setup_cost`: `≤ c n` steps, `c` a constant.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open DynLIS.CubeOuter (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (smallText aboveR aboveQ)

/-- **The constants of the program**: natural numbers. -/
structure UConsts where
  /-- `g = ⌈n^(1/r)⌉`, and there are `2 r` levels -/
  r : ℕ
  /-- exponent of the sample -/
  b : ℕ
  /-- the limits are `C lg^k n` times the bounds -/
  C : ℕ
  k : ℕ
  /-- below it every answer is computed from scratch -/
  n₀ : ℕ
  /-- limits and exponent of the program of one level -/
  K : ℕ
  x : ℕ
  q : ℕ
  /-- `S = 2^⌊p ⌊log₂ n⌋/s⌋`, about `n^(p/s)` -/
  p : ℕ
  s : ℕ

/-- Which structure is used. -/
inductive Kind where
  | scratch
  | low
  | high

/-- What preprocessing finds out: eight numbers. -/
structure Setup where
  kind : Kind
  n : ℕ
  S : ℕ
  g : ℕ
  cap : Caps

/-- `g` and the limits. -/
def capsT (N : UConsts) (n S : ℕ) : Steps (ℕ × Caps) := do
  tick
  let ℓ ← lgT n
  let g ← rootT n N.r 1 ℓ
  let Q ← rootT n 2 S ℓ
  let u ← powT ℓ N.k
  let R := (n + S * S - 1) / (S * S)
  return (g, ⟨S * R, N.C * (S * u), N.C * (n * u), N.C * ((Q + g * g * g * g * R) * u)⟩)

/-- **All numbers**, for given `S`. -/
def setupT (N : UConsts) (S n : ℕ) : Steps Setup := do
  tick
  if n < N.n₀ then return ⟨.scratch, n, S, 0, ⟨0, 0, 0, 0⟩⟩
  else if S * S ≤ n then
    let c ← capsT N n S
    return ⟨.low, n, S, c.1, c.2⟩
  else return ⟨.high, n, S, 0, ⟨0, 0, 0, 0⟩⟩

/-- `S` for the exponent `p/s`. -/
def UConsts.S (N : UConsts) (n : ℕ) : ℕ := 2 ^ (N.p * Nat.log 2 n / N.s)

/-- `S` is computed. -/
def powerT (N : UConsts) (n : ℕ) : Steps ℕ := do
  let l ← logT n n
  powT 2 (N.p * l / N.s)

/-- **The structure for these numbers.** -/
def runU (O : Nums → Outer) (N : UConsts) (κ : Setup) : Service (List Bool) :=
  match κ.kind with
  | .scratch => (smallText κ.n).S
  | .low => frameService (O ⟨κ.S, κ.g, 2 * N.r⟩).maker N.b κ.cap
  | .high => tradeText N.K N.x N.q N.q κ.S

/-- What it has in memory. -/
def runStores (O : Nums → Outer) (N : UConsts) (κ : Setup) : Stored :=
  match κ.kind with
  | .scratch => (smallText κ.n).stored
  | .low => Sized.stored ⟨frameService (O ⟨κ.S, κ.g, 2 * N.r⟩).maker N.b κ.cap, Moments (O ⟨κ.S, κ.g, 2 * N.r⟩).maker N.b κ.cap κ.n⟩
  | .high => TradeStores N.K N.x N.q N.q κ.S

/-- **The program for a given `S`.** -/
def givenU (O : Nums → Outer) (N : UConsts) (S : ℕ) : Service (List Bool) := withNums (setupT N S) (runU O N)

def givenStores (O : Nums → Outer) (N : UConsts) (S : ℕ) : Stored := withStores (setupT N S) (runStores O N)

/-- `S` first, then the other numbers. -/
def curveT (N : UConsts) (n : ℕ) : Steps Setup := do
  let S ← powerT N n
  setupT N S n

/-- **The program for the curve**, for all `n`. -/
def curveU (O : Nums → Outer) (N : UConsts) : Service (List Bool) := withNums (curveT N) (runU O N)

def curveStores (O : Nums → Outer) (N : UConsts) : Stored := withStores (curveT N) (runStores O N)

/-- The number of random bits. -/
def uBits (N : UConsts) (n S : ℕ) : ℕ := if S ^ 2 ≤ n then tapeBits N.b n else numBits N.q N.q n

/-! ### What is chosen -/

variable {O : Nums → Outer} {N : UConsts} {n S : ℕ}

theorem capsT_val (hn : 1 ≤ n) (hS : 1 ≤ S) (hr : 1 ≤ N.r) : (capsT N n S).val = (gOf (1 / N.r) n, belowCaps N.C N.k (gOf (1 / N.r) n) n S) := by
  have g := root_g hn hr
  have q := root_Q hn hS
  simp only [capsT, val_bind, val_pure, (lgT_spec n).1, (powT_spec _ _).1, g, q, div_R hS]
  unfold belowCaps askN
  rw [show gOf (1 / N.r) n * gOf (1 / N.r) n * gOf (1 / N.r) n * gOf (1 / N.r) n = gOf (1 / N.r) n ^ 4 by ring]

theorem capsT_cost (hn : 1 ≤ n) (hS : 1 ≤ S) (hr : 1 ≤ N.r) : (capsT N n S).cost ≤ (N.r + 7) * lg n + N.k + 4 := by
  have g := (rootT_spec (n := n) (r := N.r) (S := 1) hn hr le_rfl).2
  have q := (rootT_spec (n := n) (r := 2) (S := S) hn one_le_two hS).2
  have l := lgT_spec n
  have e : (N.r + 7) * lg n = (N.r + 2) * lg n + (2 + 2) * lg n + lg n := by ring
  simp only [capsT, cost_bind, cost_tick, cost_pure, l.1, (powT_spec _ _).2]
  omega

theorem lg_lin (hn : 1 ≤ n) : lg n ≤ 3 * n := by
  have : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  rw [lg_eq]; omega

/-- **The numbers cost little.** -/
theorem setup_cost (hn : 1 ≤ n) (hS : 1 ≤ S) (hr : 1 ≤ N.r) : (setupT N S n).cost ≤ (3 * N.r + N.k + 26) * n := by
  have c := capsT_cost (N := N) hn hS hr
  have l := lg_lin hn
  have e1 : (N.r + 7) * lg n ≤ (N.r + 7) * (3 * n) := Nat.mul_le_mul_left _ l
  have e2 : (3 * N.r + N.k + 26) * n = (N.r + 7) * (3 * n) + N.k * n + 5 * n := by ring
  have e3 : N.k ≤ N.k * n := Nat.le_mul_of_pos_right _ hn
  have e4 : (setupT N S n).cost ≤ 1 + (capsT N n S).cost := by
    simp only [setupT, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs <;> omega
  omega

theorem setup_scratch (h : n < N.n₀) : (setupT N S n).val = ⟨.scratch, n, S, 0, ⟨0, 0, 0, 0⟩⟩ := by
  simp only [setupT, val_bind, val_ite, val_pure, if_pos h]

theorem setup_high (h : N.n₀ ≤ n) (h' : n < S ^ 2) : (setupT N S n).val = ⟨.high, n, S, 0, ⟨0, 0, 0, 0⟩⟩ := by
  rw [sq] at h'
  simp only [setupT, val_bind, val_ite, val_pure, if_neg (not_lt.2 h), if_neg (not_le.2 h')]

theorem setup_low (h : N.n₀ ≤ n) (h' : S ^ 2 ≤ n) (hn : 1 ≤ n) (hS : 1 ≤ S) (hr : 1 ≤ N.r) :
    (setupT N S n).val = ⟨.low, n, S, gOf (1 / N.r) n, belowCaps N.C N.k (gOf (1 / N.r) n) n S⟩ := by
  rw [sq] at h'
  simp only [setupT, val_bind, val_ite, val_pure, if_neg (not_lt.2 h), if_pos h', capsT_val hn hS hr]

/-- **For `S² ≤ n` it is the program of thm:below with `c = 1/r`.** -/
theorem run_low {n₁ : ℕ} (h : N.n₀ ≤ n) (h₁ : n₁ ≤ n) (h' : S ^ 2 ≤ n) (hn : 1 ≤ n) (hS : 1 ≤ S) (hr : 1 ≤ N.r) :
    runU O N (setupT N S n).val = (belowSized O (1 / N.r) N.b N.C N.k n₁ n S).S ∧ runStores O N (setupT N S n).val = (belowSized O (1 / N.r) N.b N.C N.k n₁ n S).stored := by
  have e : belowSized O (1 / N.r) N.b N.C N.k n₁ n S = ⟨frameService (O ⟨S, gOf (1 / N.r) n, 2 * N.r⟩).maker N.b (belowCaps N.C N.k (gOf (1 / N.r) n) n S),
      Moments (O ⟨S, gOf (1 / N.r) n, 2 * N.r⟩).maker N.b (belowCaps N.C N.k (gOf (1 / N.r) n) n S) n⟩ := by
    rw [← hOf_inv hr]; exact if_neg (not_lt.2 h₁)
  rw [setup_low h h' hn hS hr, e]
  exact ⟨rfl, rfl⟩

theorem run_high (h : N.n₀ ≤ n) (h' : n < S ^ 2) : runU O N (setupT N S n).val = tradeText N.K N.x N.q N.q S ∧ runStores O N (setupT N S n).val = TradeStores N.K N.x N.q N.q S := by
  rw [setup_high h h']; exact ⟨rfl, rfl⟩

theorem run_scratch (h : n < N.n₀) : runU O N (setupT N S n).val = (smallText n).S ∧ runStores O N (setupT N S n).val = (smallText n).stored := by
  rw [setup_scratch h]; exact ⟨rfl, rfl⟩

/-! ### The number `S` of the curve -/

theorem powerT_spec (N : UConsts) (n : ℕ) : (powerT N n).val = N.S n ∧ (powerT N n).cost ≤ Nat.log 2 n + N.p * Nat.log 2 n / N.s + 2 := by
  obtain ⟨h1, h2⟩ := logT_spec n n (by omega)
  have h3 := powT_spec 2 (N.p * Nat.log 2 n / N.s)
  simp only [powerT, val_bind, cost_bind, h1, h3.1, h3.2]
  exact ⟨rfl, by omega⟩

theorem curveT_val (N : UConsts) (n : ℕ) : (curveT N n).val = (setupT N (N.S n) n).val := by
  simp only [curveT, val_bind, (powerT_spec N n).1]

theorem curve_cost (hn : 1 ≤ n) (hr : 1 ≤ N.r) : (curveT N n).cost ≤ (3 * N.r + N.k + N.p + 29) * n := by
  have h1 := powerT_spec N n
  have h2 := setup_cost (N := N) (S := N.S n) hn (Nat.pow_pos two_pos) hr
  have l : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have h3 : N.p * Nat.log 2 n / N.s ≤ N.p * n := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ l)
  have e : (3 * N.r + N.k + N.p + 29) * n = (3 * N.r + N.k + 26) * n + N.p * n + 3 * n := by ring
  simp only [curveT, cost_bind, h1.1]
  omega

end RangeLIS.Short
