import RangeLIS.Curve.ETopStatements
import RangeLIS.PaperText.XGrowSpec

/-!
# Lists with insertions and deletions for the whole curve: what is proved

**Paper:** `cor:lists`, `cor:growth`.

§19 of paper 2 (the longer text) for thm:main.  The hypothesis is always `CurveText Φ` (`ETopStatements.lean`), nothing about the inside of the structure.

| text | here |
|---|---|
| cor:lists for thm:main: "lists that never have more than `n` places, with the updates assign, empty, insert, delete" | `CurveLists` |
| cor:lists for cor:third: "is the case `α = 1/3`" | `ThirdLists` |
| cor:growth: "lists that have at most `n` places at the start and no bound later, if we replace `n` by the larger one of `n` and the present number of places in the bounds for time and space" | `CurveGrow` |
| "The first `t` updates together take at most `O(n^(1+ε))` time more than the sum of their bounds, `O(ξ^α)`" | `Paid.sum` |
| "The number of operations is still at most `n^B`"; "every build draws `polylog n` new random bits" | the probability in `GrowBounds`; `(t + 1) D log₂⁶(n + t) ≤ M` bits for `t` operations |
| "`α' = α - min(α/2, ε/4)`", "`ε/2`", "we may assume `ε ≤ α`" | `lessA`, `halfE`, with `min ε a` for `ε` |

The programs are those of paper 2: `gapV` (the array with gaps), `botV` (two cells for one), `growV` (build again).  `mem` in the statements is their memory as in `ListTradeText` and `GrowTrade`: also at every moment of the next request, and for `growV` with the old and the new structure during a build.
Not in the statements, as there: the sizes of the stored numbers; the random bits that no build has read yet; that the program is given `n₀` and the powers of `N` with real exponents, for every `N` for which it builds.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.Gap (slotNums powS slotN)
open RangeLIS.PaperText.XGap
open RangeLIS.Curve.Ind (Step)

/-! ### The programs -/

/-- **Lists of at most `n` places**, from a structure `S N` for `N` integers, for each `N`; `z` is below all values. -/
def listOf (S : ℕ → Service (List Bool)) (n : ℕ) (z : ℤ) : Dyn (List Bool) Arr Edit := gapV (botV (ofService (S (2 * slotN n))) z) n

/-- Its memory. -/
def listMem (St : ℕ → Stored) (n : ℕ) (z : ℤ) : Mem (List Bool) Arr Edit := memG (z < ·) (memB z (memS (St (2 * slotN n)))) n

/-- How many random bits a build for `m` places reads: `tapeBits b (2 slotN m)`, computed. -/
def bitsC (b m : ℕ) : Steps ℕ := do
  tick
  let q ← slotNums m
  let w ← powS q.2
  let L ← SqrtIndel.digitsS (64 * (2 * (q.1 * w)) + 127)
  tick
  return 16 * (3 * b + 20) * (L * L * L * L * L) * L

/-- **Lists of any length**, with at most `n` places at the start. -/
def growOf (S : ℕ → Service (List Bool)) (b n : ℕ) (z : ℤ) : Dyn (List Bool) Arr Edit := growV (fun ℓ => botV (ofService (S (2 * slotN (2 * ℓ)))) z) (fun ℓ => bitsC b (2 * ℓ)) n

/-- Its memory. -/
def growMem (S : ℕ → Service (List Bool)) (St : ℕ → Stored) (b n : ℕ) (z : ℤ) : Mem (List Bool) Arr Edit :=
  memV (fun ℓ => botV (ofService (S (2 * slotN (2 * ℓ)))) z) (fun ℓ => bitsC b (2 * ℓ)) n (z < ·) fun ℓ => listMem St (2 * ℓ) z

/-! ### The bounds -/

/-- `CurveBounds` for lists with at most `n` places. -/
def ListsBounds (V : Dyn (List Bool) Arr Edit) (mem : Mem (List Bool) Arr Edit) (z : ℤ) (B D : ℝ) (nbits n : ℕ) (X U Q : ℝ) : Prop :=
  ∀ xs : Arr, xs.length ≤ n → Vals (z < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (z < ·) (adv seen)) →
    let run := fun w t => play V (listW n) adv t (V.start w xs).val xs []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes nbits) fun w => AllRight (listW n) (run w t)) ∧
    ∀ w ∈ tapes nbits, ((V.start w xs).cost : ℝ) ≤ D * X ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * X ∧ mem w xs ((run w t).map Done.op) M) ∧ (∀ x ∈ run w t, ∀ l r, x.op = .ask l r → (x.steps : ℝ) ≤ D * Q) ∧
        ∀ m : ℕ, (((editTimes (run w t)).take m).sum : ℝ) ≤ D * (X + m * U)

/-- **The steps of a run on a list of any length**: every query keeps the bound for the number of places at its moment, and all updates together take at most `X` more than the sum of the bounds for the number of places at their moments. -/
structure Paid (X : ℝ) (FU FQ : ℕ → ℝ) (L : List (Done Arr Edit)) : Prop where
  asks : ∀ d ∈ L, ∀ l r, d.op = .ask l r → (d.steps : ℝ) ≤ FQ d.arr.length
  sum : psum (fun _ => true) (fun d => (d.steps : ℝ)) L ≤ X + psum (fun _ => true) (fun d => FU d.arr.length) L

/-- For lists with at most `n` places at the start and no bound later; `x`, `u`, `q` are the exponents of the bounds.  `M` random bits are at hand for `t` operations.  (Every first part of a run is a run with a smaller `t`.) -/
def GrowBounds (V : Dyn (List Bool) Arr Edit) (mem : Mem (List Bool) Arr Edit) (z : ℤ) (B D : ℝ) (n : ℕ) (x u q : ℝ) : Prop :=
  ∀ xs : Arr, xs.length ≤ n → Vals (z < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (z < ·) (adv seen)) → ∀ t M : ℕ, (t + 1) * (D * Real.logb 2 ((n + t : ℕ) : ℝ) ^ 6) ≤ M →
    let run := fun w => play V freeW adv t (V.start w xs).val xs []; let bound := fun (e : ℝ) (m : ℕ) => D * ((max n m : ℕ) : ℝ) ^ e
    ((t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes M) fun w => AllRight freeW (run w)) ∧
      ∀ w ∈ tapes M, ((V.start w xs).cost : ℝ) ≤ D * (n : ℝ) ^ x ∧ Paid (D * (n : ℝ) ^ x) (bound u) (bound q) (run w) ∧
        let qs := (run w).map Done.op; ∃ Z : ℕ, (Z : ℝ) ≤ bound x (dataOn freeW xs qs).length ∧ mem w xs qs Z

/-! ### The statements -/

/-- "`α' = α - min(α/2, ε/4)`", for `ε ≤ α`. -/
noncomputable def lessA (a ε : ℝ) : ℝ := a - min ε a / 4
/-- "`ε/2` in place of `ε`", for `ε ≤ α`. -/
noncomputable def halfE (a ε : ℝ) : ℝ := min ε a / 2

/-- The structure for `N` integers that is used. -/
noncomputable def innerText (Φ : ℕ → Step) (P : Rates.Plan) (b c k : ℕ) (C a ε : ℝ) (n₀ N : ℕ) : Sized := wholeText Φ P b c k C (lessA a ε) (halfE a ε) n₀ N

/-- **cor:lists for thm:main.** -/
def CurveLists (Φ : ℕ → Step) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), let Z := innerText Φ P b c k C a ε n₀
  ∀ n : ℕ, 2 ≤ n → (tapeBits b (2 * slotN n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (fun N => (Z N).S) n z) (listMem (fun N => (Z N).stored) n z) z B D (tapeBits b (2 * slotN n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))

/-- **cor:lists for cor:third**: each query in `n^(1/3+ε)`, the first `m` updates in `n^(1+ε) + m n^(1/3)` together. -/
def ThirdLists (Φ : ℕ → Step) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), let Z := innerText Φ P b c k C (1 / 3) ε n₀
  ∀ n : ℕ, 2 ≤ n → (tapeBits b (2 * slotN n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (fun N => (Z N).S) n z) (listMem (fun N => (Z N).stored) n z) z B D (tapeBits b (2 * slotN n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ))

/-- **cor:growth.** -/
def CurveGrow (Φ : ℕ → Step) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), let Z := innerText Φ P b c k C a ε n₀
  ∀ n : ℕ, 2 ≤ n → ∀ z : ℤ, GrowBounds (growOf (fun N => (Z N).S) b n z) (growMem (fun N => (Z N).S) (fun N => (Z N).stored) b n z) z B D n (1 + ε) a (Rates.curve a + ε)

end RangeLIS.Curve.Top
