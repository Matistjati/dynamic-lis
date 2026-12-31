import RangeLIS.Curve.ETopStatements
import RangeLIS.PaperText.QWhole

/-!
# Above one third only powers of the logarithm are lost: the statement (thm:above-third)

**Paper:** `thm:above-third`.

Frame, adversaries and probability are those of `CurveText` (`ETopStatements.lean`).

| words of the text | here |
|---|---|
| "for `n` below a constant that depends on `ε` and `B` we compute every answer from scratch" | `scratch` for `n < n₀` |
| "Let `0 < ε ≤ 1/6` and `B ≥ 1`" | `ε`, `B`; larger `ε` are allowed (`e = 3 min(ε, 1/6) / 8`) |
| "all integers `n ≥ 2` and `S` with `n^(1/3+ε) ≤ S ≤ n`" | `∀ n S : ℕ`; all constants come before `n` and `S` |
| "There is a number `κ`" | `κ` depends on `ε` and `B` only |
| eq:n-powers: `F = ⌈n^(e²/100)⌉`, `d = ⌈1/e⌉ - 2`, `J_j = ⌈n^(3e - j e²/4)⌉` | `abovePar`; `R = ⌈n/S²⌉`, `J_* = ⌈√(S/R)⌉` (`aboveJs`) |
| "The structure is that of lem:right with these numbers" | `Stage.right`, for `S² ≤ n` |
| "For `S ≥ √n` this is thm:one-level" | `tradeText` of paper 2, for `S² > n` |
| "all answers are right with probability at least `1 - n^(-B)`" | first part of `CurveBounds` |
| "preprocessing time and space `O(n log^κ n)`" | `D X`, `X = n L^κ`, `L = log₂ n`; space at every moment (`Moments`, `TradeStores`) |
| "the first `t` assignments take `O(t S log^κ n)`" | `D (n + m S) L^κ`, in addition to the preprocessing: weaker than the text for `m < n/S`; see `above_late` |
| "a query takes `O(√(n/S) log^κ n)`" | `D V`, `V = √(n/S) L^κ`, in the worst case |

The time bounds hold on every tape.  **Not in the statement**: that the powers of `n` are given to the program and not computed.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open DynLIS.CubeOuter (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below.Trade (Stored tradeText TradeStores)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (up sd)
open RangeLIS.Curve.Top

/-- `R = ⌈n/S²⌉`. -/
noncomputable def aboveR (n S : ℕ) : ℕ := ⌈(n : ℝ) / (S : ℝ) ^ 2⌉₊

/-- `J_* = ⌈√(S/R)⌉`. -/
noncomputable def aboveJs (n S : ℕ) : ℕ := ⌈√((S : ℝ) / aboveR n S)⌉₊

/-- `⌈√(n/S)⌉`. -/
noncomputable def aboveQ (n S : ℕ) : ℕ := ⌈√((n : ℝ) / S)⌉₊

/-- **The numbers of eq:n-powers**: powers of `n`, and not of `R`. -/
noncomputable def abovePar (e : ℝ) (n S : ℕ) : Par := ⟨n, S, aboveR n S, up (e ^ 2 / 100) n, sd e, fun i => up (3 * e - i * e ^ 2 / 4) n, aboveQ n S⟩

/-- The limits: an epoch has `S R` events; budgets `C S lg^k`, `C n lg^k`, `C ⌈√(n/S)⌉ lg^k`. -/
noncomputable def aboveCaps (C k n S : ℕ) : Caps := ⟨S * aboveR n S, C * (S * lg n ^ k), C * (n * lg n ^ k), C * (aboveQ n S * lg n ^ k)⟩

/-- **The constants of the program**: `e`, exponent `b` of the sample and depth, limits `C`, `k`; the bound `n₀`; and those of `tradeText`: `K`, `x`, `a`. -/
structure Nums where
  e : ℝ
  b : ℕ
  C : ℕ
  k : ℕ
  n₀ : ℕ
  K : ℕ
  x : ℕ
  a : ℕ

/-- The group program. -/
noncomputable def aboveMaker (Φ : ℕ → Step) (N : Nums) (n S : ℕ) : Maker := rootMaker (Φ N.b) (abovePar N.e n S) noMaker (Stage.right (abovePar N.e n S) (aboveJs n S) N.b)

/-- The program for `S² ≤ n`. -/
noncomputable def rightText (Φ : ℕ → Step) (N : Nums) (n S : ℕ) : Sized := ⟨curveService (aboveMaker Φ N n S) N.b (aboveCaps N.C N.k n S), Moments (aboveMaker Φ N n S) N.b (aboveCaps N.C N.k n S) n⟩

/-- The program for small `n`. -/
def smallText (n : ℕ) : Sized := ⟨scratch, fun σ M => σ.size + 1 ≤ M ∧ ∀ l r, r < n → σ.size + (scratch.ask σ l r).cost ≤ M⟩

/-- **The program**, which is given `S`. -/
noncomputable def aboveText (Φ : ℕ → Step) (N : Nums) (n S : ℕ) : Service (List Bool) :=
  if n < N.n₀ then (smallText n).S else if S ^ 2 ≤ n then (rightText Φ N n S).S else tradeText N.K N.x N.a N.a S

/-- What it has in memory. -/
noncomputable def AboveStores (Φ : ℕ → Step) (N : Nums) (n S : ℕ) : Stored :=
  if n < N.n₀ then (smallText n).stored else if S ^ 2 ≤ n then (rightText Φ N n S).stored else TradeStores N.K N.x N.a N.a S

/-- The number of fair bits. -/
noncomputable def aboveBits (N : Nums) (n S : ℕ) : ℕ := if S ^ 2 ≤ n then tapeBits N.b n else numBits N.a N.a n

/-- **Above one third only powers of the logarithm are lost** (thm:above-third): one exponent `κ` for all `S` with `n^(1/3+ε) ≤ S ≤ n`. -/
def AboveText (Φ : ℕ → Step) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : Nums) (κ : ℕ) (D : ℝ), ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n →
  let L := Real.logb 2 n ^ κ
  (aboveBits N n S : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    CurveBounds (aboveText Φ N n S) (AboveStores Φ N n S) B D (aboveBits N n S) n (n * L) (S * L) (√((n : ℝ) / S) * L)

/-- **What is to be proved here**, from the same hypothesis as `ThmCurve`. -/
def ThmAbove : Prop := ∀ (Φ : ℕ → Step) (Ψ : ∀ b, Sense (Φ b)) (b₀ : ℕ), (∀ b, b₀ ≤ b → Ind.Parts b (Φ b) (Ψ b)) → AboveText Φ

end RangeLIS.Curve.Above
