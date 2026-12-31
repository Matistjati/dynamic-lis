import RangeLIS.PaperText.QOps
import RangeLIS.PaperText.EBelowRun

/-!
# What the parts have to supply when `S` is free, and the final statement

* **`Run a c`**: the library's `Ctx a c` (a run that is fixed in advance, with good random numbers) with the number `S` and `Fit n S`.  All facts about a `Ctx` stay (`C.toCtx`: points, dates, scores, and `LHist.lean`, `LSince.lean`); only the parameters `C.par` are new.
* **`Born`**: the term belongs to the outer partition with scale `H = S R²` and cutoff `S²`.
* **`TermGood O Inv k K e`**: the contract of the terms of kind `k`, with `u = K lg^e n`:

| | leaf | low | high |
|---|---|---|---|
| `build` from `m` points | `u (m + S)` | `u (m + S²)` | `u (m + S²)` |
| `edit` in the span, on average | `u S` | `u S` | `u S` |
| `ask` | `u (R⁴ + √(n/S))` | same | same |

  There are at most `lg n · n/S²` splits of the outer partition, and `S ≤ n`, so the sum of the first row is `Õ(n)`.  (For `S ≥ √n` there is one leaf and nothing else: `S²` may be larger than `n`.)
* **`Parts a c`**: three kinds of terms with such contracts.
* **`TradeText`**: the theorem in the words of the paper, for a program with the given number `S`; **`TradePowers`**: for every real `α` in `[3/7, 1]`, with `S = ⌈n^α⌉`.  **`ThmTrade`**: both for every program from such parts.

**A leaf cannot be the leaf of paper 2**: there it is one small piece, and a query takes `Õ(S)` steps, more than `R⁴ + √(n/S)`.  A leaf has at most `2S²` points in an epoch; it is the structure of `lem:one-level` for its span: an own partition with scale and
cutoff `S`, short transfers (`lem:general` (a)) for its leaves and low rectangles, layers with legs (`lem:general` (b)) and the selector (`LayerPick`) for its high ones, built again after `S` own events.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (Env TermOps EpochOps Ctx unit)
open RangeLIS.BelowHalf.Odds (tapes numBits)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary arr policy assignTimes)

variable {a c : ℕ}

/-! ### The fixed run -/

/-- **A run that is fixed in advance, with good random numbers**, and the number `S`. -/
structure Run (a c : ℕ) extends Ctx a c where
  S : ℕ
  fit : Fit n S

/-- What the operations are told.  (Not `C.env`: that is the library's choice of sizes.) -/
def Run.par (C : Run a c) : Env := envQ C.n C.S (2 * C.f.length) C.ws

theorem Run.sized (C : Run a c) : Sized C.n C.S := Trade.sized C.fit

/-- **The term `en` belongs to a right outer partition of the points at the date `s`**, with scale `H` and cutoff `S²`. -/
def Born (C : Run a c) (s : ℕ) (en : Entry) : Prop :=
  ∃ p : Part, IsPart (C.pts s) 0 (wide C.f) 256 (sizeH C.n C.S) (C.S * C.S) (perNode 256 C.n) 0 (2 * C.n) p ∧ en ∈ p.entries

/-! ### Contracts -/

/-- What a term may cost at its birth besides its points. -/
def extra (S : ℕ) : Kind → ℕ
  | .leaf => S
  | _ => S * S

/-- **The contract of one kind of terms.**  `Inv C s t en x φ`: the state `x` of the term `en`, built at the date `s`, is right at the date `t`, with potential `φ`. -/
structure TermGood (O : TermOps) (Inv : Run a c → ℕ → ℕ → Entry → O.State → ℕ → Prop) (k : Kind) (K e : ℕ) : Prop where
  build : ∀ (C : Run a c) (s : ℕ) (en : Entry), s ≤ C.zs.length → Born C s en → en.term.kind = k → let r := O.build C.par en
    Inv C s s en r.val 0 ∧ r.cost ≤ unit K e C.n * (en.pts.length + extra C.S en.term.kind)
  keep : ∀ (C : Run a c) (s t : ℕ) (en : Entry) (x : O.State) (φ : ℕ), Inv C s t en x φ → s ≤ t → t < s + sizeE C.n C.S → (h : t < C.zs.length) →
    ¬ en.term.Sees C.zs[t].head.2 → Inv C s (t + 1) en x φ
  edit : ∀ (C : Run a c) (s t : ℕ) (en : Entry) (x : O.State) (φ : ℕ), Inv C s t en x φ → s ≤ t → t < s + sizeE C.n C.S → (h : t < C.zs.length) → en.term.Sees C.zs[t].head.2 →
    let r := O.edit C.par x C.zs[t].head C.zs[t].fill
    ∃ φ', Inv C s (t + 1) en r.val φ' ∧ r.cost + φ' ≤ φ + unit K e C.n * C.S
  ask : ∀ (C : Run a c) (s t : ℕ) (en : Entry) (x : O.State) (φ : ℕ), Inv C s t en x φ → s ≤ t → t ≤ C.zs.length → ∀ i j, en.term.Has i j → let r := O.ask C.par x i j
    r.val = C.H t i j ∧ r.cost ≤ unit K e C.n * sizeA C.n C.S

/-- **Everything that the parts have to supply**, for at most `n ^ a` operations and error `n ^ (-c)`. -/
structure Parts (a c : ℕ) where
  leaf : TermOps
  low : TermOps
  high : TermOps
  leafInv : Run a c → ℕ → ℕ → Entry → leaf.State → ℕ → Prop
  lowInv : Run a c → ℕ → ℕ → Entry → low.State → ℕ → Prop
  highInv : Run a c → ℕ → ℕ → Entry → high.State → ℕ → Prop
  K : ℕ
  e : ℕ
  leafGood : TermGood leaf leafInv .leaf K e
  lowGood : TermGood low lowInv .low K e
  highGood : TermGood high highInv .high K e

/-! ### The final statement -/

/-- What is stored: tape, first array, policy, number of operations, number of words. -/
abbrev Stored := List Bool → List ℤ → Policy → ℕ → ℕ → Prop

/-- A program with a given number `S`, its constants, and what it stores. -/
abbrev Prog := (K e a c S : ℕ) → Service (List Bool)
abbrev StoredQ := (K e a c S : ℕ) → Stored

/-- One run of the theorem: `U` bounds an assignment and `V` a query, without constant and logarithms. -/
def Bounds (S : Service (List Bool)) (St : Stored) (B D : ℝ) (C a n : ℕ) (U V : ℝ) : Prop :=
  ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
    let run := fun w t => E.play S adv t (S.start w (arr n A)).val A []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (numBits a a n)) fun w => E.AllRight (run w t)) ∧
    ∀ w ∈ tapes (numBits a a n), ((S.start w (arr n A)).cost : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧ St w (arr n A) (policy adv) t M) ∧
        (∀ x ∈ run w t, ∀ l r, x.op = .report l r → (x.steps : ℝ) ≤ D * V * Real.logb 2 n ^ C) ∧
        ∀ t' : ℕ, (((assignTimes (run w t)).take t').sum : ℝ) ≤ t' * (D * U * Real.logb 2 n ^ C)

/-- **The theorem for every given number `S`** with `n^(3/7) ≤ S ≤ n` (`Fit n S`), for the real number `B`: for each `n` a program that knows `S`.  Against every adversary that sees the answers, the first `n^B` operations are all right with probability at least `1 - n^(-B)`; and
**for every outcome of the random bits** preprocessing takes `Õ(n)` time, `Õ(n)` words are stored at every moment, each query takes `Õ((n/S²)⁴ + √(n/S))` time, and in every prefix the assignments take `Õ(S)` time on average.  `D`, `C` do not depend on `n` and `S`.
For `S ≥ √n` the query is `Õ(√(n/S))`: `lem:one-level` for the whole grid. -/
def TradeText (P : Prog) (St : StoredQ) (B : ℝ) : Prop :=
  ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊
    ∀ n S : ℕ, Fit n S → (numBits a a n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
      Bounds (P K e a a S) (St K e a a S) B D C a n S (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S))

/-- **The theorem for powers of `n`**: for every real `α` with `3/7 ≤ α ≤ 1`, with `S = ⌈n^α⌉`, assignments take `Õ(n^α)` and queries `Õ(n^β)`, `β = max (4 - 8α) ((1 - α)/2)`.  `D`, `C` do not depend on `α`.  The program is given the number `S` (it does not compute the power of `n`). -/
def TradePowers (P : Prog) (St : StoredQ) (B : ℝ) : Prop :=
  ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊
    ∀ α : ℝ, 3 / 7 ≤ α → α ≤ 1 → ∀ n : ℕ, 2 ≤ n → let S := ⌈(n : ℝ) ^ α⌉₊
      (numBits a a n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧ Bounds (P K e a a S) (St K e a a S) B D C a n ((n : ℝ) ^ α) ((n : ℝ) ^ max (4 - 8 * α) ((1 - α) / 2))

/-- **The goal of the frame**: the theorem for the whole program, for any parts with the contracts (one choice of parts for each `B`: `a = c = ⌈B⌉`; the operations do not depend on it), any file `srv` and `St`, what it stores. -/
def ThmTrade (srv : Index (List Bool) → Service (List Bool)) (St : EpochOps → StoredQ) : Prop :=
  ∀ leaf low high : TermOps, (∀ a c : ℕ, ∃ P : Parts a c, P.leaf = leaf ∧ P.low = low ∧ P.high = high) →
    ∀ B : ℝ, 1 ≤ B → TradeText (textQ srv leaf low high) (St (epochQ leaf low high)) B ∧ TradePowers (textQ srv leaf low high) (St (epochQ leaf low high)) B

end RangeLIS.PaperText.Below.Trade
