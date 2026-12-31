import RangeLIS.Curve.ETopDefs
import RangeLIS.Curve.ERightPar
import RangeLIS.PaperText.XGapDefs
import RangeLIS.Curve.ETopScratch

/-!
# The theorem of the paper for the whole curve: the statement

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

Runs, answers, adversaries and probability are those of paper 2 (`TradeText` in `PaperText/QSpec.lean`; `E.play`, `E.AllRight`, `E.Op`, `E.lisT` in `PaperText/EBelowRun.lean`).

| words of the text (thm:main) | here |
|---|---|
| "real numbers `0 < α < 1`, `ε > 0`, `B ≥ 1`" | `a`, `ε`, `B`; `a = 1` is allowed |
| "arrays of `n ≥ 2` integers with the operations `assign an integer to a position` and `report LIS(A[l..r])`" | `A : ℕ → ℤ`, `Op.assign`, `Op.report`, `1 ≤ l ≤ r ≤ n` (`Op.In`); `lisT` is the brute-force LIS |
| "any adversary that chooses every operation from the answers reported so far" | `Adversary`.  **A history that is fixed before the draw is a special case**: `adv seen = ops[seen.length]` |
| "any number `t ≤ n^B` of operations.  With probability at least `1 - n^(-B)` all answers are right" | first part of `CurveBounds`; `tapes`: fair bits, read once |
| "For *every* outcome of the random bits" | `∀ w ∈ tapes …`: the program has limits (`ETopDefs.lean`) |
| "preprocessing takes `O(n^(1+ε))` time" | the cost of `start` |
| "every single query takes `O(n^(β(α)+ε))` time", `β = max {1-2α, (1-α)/2}` | `Rates.curve a + ε` |
| "the first `m` assignments take `O(n^(1+ε) + m n^α)` time together, for every `m`" | `D (X + m U)` |
| "never more than `O(n^(1+ε))` words" | during the preprocessing at most its steps; then `Sized.holds`: after every operation, and **at every moment of the next one** (`Moments`): what is stored and all steps of the piece of work that is going on.  Stored are the file, the mirror, the random integers, and one word for each step of the present epoch |
| "The constants depend on `α`, `ε` and `B` only" | the constants come before `n` |
| "`polylog n` random bits" | `tapeBits` |
| "for smaller `n` we compute every answer from scratch" | `scratch` for `n < n₀` (`wholeText`) |

**Not in the statement**: how many bits the stored numbers have; that the numbers `n^x` are given and not computed.

`Φ b` is the program of one step of the induction for the exponent `b` of the sample (`Comp.compose T b`); `ThmCurve` says what is proved here: the theorem from the parts of that step.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open RangeLIS.BelowHalf (Service Policy)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary arr policy assignTimes)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.PaperText.Below.TextFile (assignT)
open RangeLIS.Curve.Ind

/-- **The program** for the plan `P`, the exponent `b` of the sample and the depth, and the constants `c`, `k`, `C` of the epoch and the limits.
The rounded powers of `n` in it (`P.par n`, `P.stage n b`, `capsOf …`) are natural numbers that depend on `n` alone; the program is given them and does not compute them, and only for them the definition is `noncomputable`. -/
noncomputable def curveText (Φ : ℕ → Step) (P : Rates.Plan) (b c k : ℕ) (C a ε : ℝ) (n : ℕ) : Service (List Bool) :=
  curveService (rootMaker (Φ b) (P.par n) noMaker (P.stage n b)) b (capsOf P c k C a ε n)

/-- **At most `M` words at every moment of the next request**, whichever it is, as `During` in paper 2: what is stored, and one word for each step of the piece of work that is going on, also for what is given back at once.  Arrays are written in place. -/
structure Moments (A : Maker) (B : ℕ) (cap : Caps) (n : ℕ) (σ : (curveService A B cap).State) (M : ℕ) : Prop where
  /-- a query -/
  ask : ∀ l r, stateWords σ + ((curveService A B cap).ask σ l r).cost ≤ M
  /-- an assignment while the file is changed -/
  file : ∀ p v, p < n → stateWords σ + (assignT σ.1 p v).cost ≤ M
  /-- then the frame gets the events of the file, one at a time.  It has got `zs` and works on `z`: what is stored after `zs`, all steps of the file, and the steps for `z`.  If `z` ends an epoch, the old and the new group are both in the sum -/
  event : ∀ p v, p < n → ∀ zs z, zs ++ [z] <+: (assignT σ.1 p v).val.2 → stateWords (σ.1, (pushesT σ.2.pay zs).val) + (assignT σ.1 p v).cost + (pushT (pushesT σ.2.pay zs).val z).cost ≤ M

/-- A structure, and what "at most `M` words, now and at every moment of the next request" means for its states. -/
structure Sized where
  S : Service (List Bool)
  holds : S.State → ℕ → Prop

/-- "After `t` operations at most `M` words." -/
def Sized.stored (Z : Sized) : Stored := fun w L π t M => Z.holds (Z.S.reach π t (Z.S.start w L).val []).1 M

/-- **The program for every `n`**: from scratch below `n₀`. -/
noncomputable def wholeText (Φ : ℕ → Step) (P : Rates.Plan) (b c k : ℕ) (C a ε : ℝ) (n₀ n : ℕ) : Sized :=
  if n < n₀ then ⟨scratch, fun σ M => σ.size + 1 ≤ M ∧ ∀ l r, r < n → σ.size + (scratch.ask σ l r).cost ≤ M⟩
  else ⟨curveText Φ P b c k C a ε n, Moments (rootMaker (Φ b) (P.par n) noMaker (P.stage n b)) b (capsOf P c k C a ε n) n⟩

/-- **One run of the theorem**: `X` bounds preprocessing and space, `U` an assignment, `V` a query, up to the constant `D`. -/
def CurveBounds (S : Service (List Bool)) (St : Stored) (B D : ℝ) (nbits n : ℕ) (X U V : ℝ) : Prop :=
  ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
    let run := fun w t => PaperText.E.play S adv t (S.start w (arr n A)).val A []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes nbits) fun w => PaperText.E.AllRight (run w t)) ∧
    ∀ w ∈ tapes nbits, ((S.start w (arr n A)).cost : ℝ) ≤ D * X ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * X ∧ St w (arr n A) (policy adv) t M) ∧
        (∀ x ∈ run w t, ∀ l r, x.op = .report l r → (x.steps : ℝ) ≤ D * V) ∧
        ∀ m : ℕ, (((assignTimes (run w t)).take m).sum : ℝ) ≤ D * (X + m * U)

/-- **The theorem for the whole curve**, for all real numbers `0 < a ≤ 1`, `ε > 0`, `B ≥ 1`: for every `n ≥ 2` a program such that against every adversary that sees the answers the first `n^B` operations are all right with probability at least `1 - n^(-B)`; and **for every outcome of the random bits** preprocessing takes
`O(n^(1+ε))` time, never more than `O(n^(1+ε))` words are used, each query takes `O(n^(max(1-2a, (1-a)/2) + ε))` time, and the first `m` assignments take `O(n^(1+ε) + m n^a)` time together. -/
def CurveText (Φ : ℕ → Step) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), ∀ n : ℕ, 2 ≤ n →
  (tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    CurveBounds (wholeText Φ P b c k C a ε n₀ n).S (wholeText Φ P b c k C a ε n₀ n).stored B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))

/-- **The point `(1/3, 1/3)`**: each query in `n^(1/3+ε)`, the first `m` assignments in `n^(1+ε) + m n^(1/3)` together. -/
def CurveThird (Φ : ℕ → Step) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), ∀ n : ℕ, 2 ≤ n →
  (tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
    CurveBounds (wholeText Φ P b c k C (1 / 3) ε n₀ n).S (wholeText Φ P b c k C (1 / 3) ε n₀ n).stored B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ))

/-! ### Empty cells -/

section cells
open RangeLIS.PaperText.XGap (Dyn World Adv Op botV ofService cellsW CellsOk Vals play AllRight editTimes serve)

/-- The state after the first `t` requests of an adversary (`play` lists what was done). -/
def cellState (V : Dyn (List Bool) Arr (ℕ × Option ℤ)) (adv : Adv (ℕ × Option ℤ)) : ℕ → V.State → Arr → List (Option ℕ) → V.State
  | 0, σ, _, _ => σ
  | t + 1, σ, a, seen =>
    let R := serve V cellsW σ a (adv seen)
    cellState V adv t R.1 R.2.1 (R.2.2.ans :: seen)

theorem cellState_succ (V : Dyn (List Bool) Arr (ℕ × Option ℤ)) (adv : Adv (ℕ × Option ℤ)) (t : ℕ) (σ : V.State) (a : Arr) (seen : List (Option ℕ)) : cellState V adv (t + 1) σ a seen =
    cellState V adv t (serve V cellsW σ a (adv seen)).1 (serve V cellsW σ a (adv seen)).2.1 ((serve V cellsW σ a (adv seen)).2.2.ans :: seen) := rfl

/-- `CurveBounds` for an array of `n` cells, each an integer or empty: the update `(p, c)` puts `c` into the cell `p` (`none` empties it); positions count from 0; all values that occur are above `b`.  `holds σ M`: at most `M` words in the state `σ` and at every moment of the next request (one word more for the reduction). -/
def CellBounds (V : Dyn (List Bool) Arr (ℕ × Option ℤ)) (holds : V.State → ℕ → Prop) (b : ℤ) (B D : ℝ) (nbits n : ℕ) (X U Q : ℝ) : Prop :=
  ∀ xs : Arr, xs.length = n → Vals (b < ·) xs → ∀ adv : Adv (ℕ × Option ℤ), (∀ seen, CellsOk (b < ·) n (adv seen)) →
    let run := fun w t => play V cellsW adv t (V.start w xs).val xs []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes nbits) fun w => AllRight cellsW (run w t)) ∧
    ∀ w ∈ tapes nbits, ((V.start w xs).cost : ℝ) ≤ D * X ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * X ∧ holds (cellState V adv t (V.start w xs).val xs []) M) ∧ (∀ x ∈ run w t, ∀ l r, x.op = .ask l r → (x.steps : ℝ) ≤ D * Q) ∧ ∀ m : ℕ, (((editTimes (run w t)).take m).sum : ℝ) ≤ D * (X + m * U)

/-- **The same with empty cells**, from the structure for `2n` integers, with a given number `z` below all values (as in `ListTradeText`: paper 2 has the same reduction, `botV`): one update is one assignment. -/
def CurveCells (Φ : ℕ → Step) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), ∀ n : ℕ, 2 ≤ n →
  (tapeBits b (2 * n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    CellBounds (botV (ofService (wholeText Φ P b c k C a ε n₀ (2 * n)).S) z) (wholeText Φ P b c k C a ε n₀ (2 * n)).holds z B D (tapeBits b (2 * n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))

end cells

/-- **The theorem from its parts**: it holds for every step of the induction that has its parts for all large exponents. -/
def ThmCurve : Prop := ∀ (Φ : ℕ → Step) (Ψ : ∀ b, Sense (Φ b)) (b₀ : ℕ), (∀ b, b₀ ≤ b → Ind.Parts b (Φ b) (Ψ b)) → CurveText Φ ∧ CurveThird Φ ∧ CurveCells Φ

end RangeLIS.Curve.Top
