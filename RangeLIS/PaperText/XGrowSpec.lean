import RangeLIS.PaperText.XGrowMemDefs

/-!
# Lists of any length: what is proved

Section 20 of paper 1 of both papers, the last corollary.  "An amortised bound now means that the first `k` insertions and deletions take at most the sum of their bounds together" (`Cheap`, `XGrowTurn.lean`): `m` is the number of places at the moment of each operation.

* **`GrowTrade`**: paper 2, cor:growth-below, for powers of `n`.
* **`GrowRanges`**: paper 1, cor:growth for cor:indel (a).

"If we replace `n` by `max(n, m)` in the bounds **for time and space**": the memory (`memV`, `XGrowMemDefs.lean`) is that of the structure of the last build, also while it serves the next request, and, if the next update builds anew, all steps of that build besides.  Random bits that no build has read yet are not counted: a program draws them when it builds.  The memory of the
first build is at most its steps.

The sizes of the stored numbers are not in these statements.  Between two builds the state is that of the structure for `2ℓ` places, for which `list_sized` and `cor_indel_sized` say it.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Gap Steps
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (tradeText)

/-- **The program of paper 2 for lists of any length**, with at most `n` places at the start.  `Sz ℓ` is the number `S` for a structure that is built with `ℓ`; it is given for each `ℓ`, and computing it is not counted. -/
def growTrade (K e a : ℕ) (Sz : ℕ → ℕ) (n : ℕ) (b : ℤ) : Dyn (List Bool) Arr Edit := growV (fun ℓ => botV (ofService (tradeText K e a a (4 * Sz ℓ))) b) (fun ℓ => bitsT a (2 * ℓ)) n

/-- Its memory. -/
def GrowStores (K e a : ℕ) (Sz : ℕ → ℕ) (n : ℕ) (b : ℤ) : Mem (List Bool) Arr Edit := memV (fun ℓ => botV (ofService (tradeText K e a a (4 * Sz ℓ))) b) (fun ℓ => bitsT a (2 * ℓ)) n (b < ·) fun ℓ => ListStores K e a a (Sz ℓ) (2 * ℓ) b

/-- **cor:growth-below** (paper 2). "Let `m` be the present number of places.  For `S = ⌈n^α⌉`, the corollary holds for lists that have at most `n` places at the start and no bound later, if we replace `n` by `max(n, m)` in the bounds for time and space.  The number of operations is still at most `n^B`.  The first `t'` updates now take at most the sum of their bounds together.
From time to time the structure is built again, and every build draws new random bits."

For every number `t` of operations and every number `M ≥ (t + 1) D lg²(n + t)` of random bits: all answers are right with probability at least `1 - n^(-B)` if `t ≤ n^B`; for every outcome of the random bits the start takes `D n lg^C n`, every query `D max(n,m)^γ lg^C max(n,m)` with `γ = max (4 - 8α) ((1 - α)/2)`, and the updates together at most the sum of
`D max(n,m)^α lg^C max(n,m)` over them; the memory after the `t` operations, and during the next one, is at most `D max(n,m) lg^C max(n,m)` words for the `m` of that moment.  (All updates that were done by then: any first part of a run is a run with a smaller `t`.) -/
def GrowTrade (B : ℝ) : Prop :=
  ∃ (K e C : ℕ) (D : ℝ), let a := ⌈2 * B⌉₊ + 3
    ∀ α : ℝ, 3 / 7 ≤ α → α ≤ 1 → ∀ n : ℕ, 2 ≤ n → ∀ b : ℤ, let Sz := fun ℓ : ℕ => ⌈((2 * ℓ : ℕ) : ℝ) ^ α⌉₊; let V := growTrade K e a Sz n b
      ∀ xs : Arr, xs.length ≤ n → Vals (b < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (b < ·) (adv seen)) → ∀ t M : ℕ, (t + 1) * (D * Real.logb 2 ((n + t : ℕ) : ℝ) ^ 2) ≤ M →
        let run := fun w => play V freeW adv t (V.start w xs).val xs []; let bound := fun (x : ℝ) (m : ℕ) => D * ((max n m : ℕ) : ℝ) ^ x * Real.logb 2 ((max n m : ℕ) : ℝ) ^ C
        ((t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes M) fun w => AllRight freeW (run w)) ∧
          ∀ w ∈ tapes M, ((V.start w xs).cost : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧ Cheap (fun _ => true) (bound α) (bound (max (4 - 8 * α) ((1 - α) / 2))) (run w) ∧
            let qs := (run w).map Done.op; ∃ Z : ℕ, (Z : ℝ) ≤ bound 1 (dataOn freeW xs qs).length ∧ GrowStores K e a Sz n b w xs qs Z

/-- **The deterministic program of paper 1 for lists of any length.**  `E ℓ` is the period for a structure that is built with `ℓ`; as in cor:line it is given (here for each `ℓ`), and computing it is not counted. -/
def growWorst (E : ℕ → ℕ) : Dyn (List Bool) Arr Edit := growV (fun ℓ => quietV (worV (E ℓ))) noBits 1

/-- Its memory. -/
def GrowWorstStores (E : ℕ → ℕ) : Mem (List Bool) Arr Edit := memV (fun ℓ => quietV (worV (E ℓ))) noBits 1 (fun _ => True) fun ℓ _ => memG (fun _ => True) (memW (E ℓ)) (2 * ℓ) ()

/-- **cor:growth for cor:indel (a)** (paper 1). "Holds without a bound for `m`, if we replace `n` by `m` in the bounds for time and space."  For a list of any length at the start: every answer is right; every single query takes at most `K (m+1)^(a+ε)`, every single operation that assigns to a place or empties it `K (m+1)^(1-a+ε)`, and the insertions and deletions together at most
the sum of `K (m+1)^(1-a+ε)` over them; the start takes `K (m+1)^(1+ε)`, and so many words are stored after the `t` operations and during the next one, for the `m` of that moment.  The program reads no random bits (it gets none).

The period is that of cor:line for the array of the proof, `⌈(N+1)^a⌉` with `N = slotN (2ℓ)`, for each `ℓ`. -/
def GrowRanges : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → let E := fun ℓ : ℕ => ⌈((slotN (2 * ℓ) : ℝ) + 1) ^ a⌉₊; ∀ (xs : Arr) (adv : Adv Edit) (t : ℕ), let V := growWorst E; let run := play V freeW adv t (V.start [] xs).val xs []
    AllRight freeW run ∧ ((V.start [] xs).cost : ℝ) ≤ K * ((xs.length : ℝ) + 1) ^ (1 + ε) ∧ Cheap Edit.moves (fun m => K * ((m : ℝ) + 1) ^ (1 - a + ε)) (fun m => K * ((m : ℝ) + 1) ^ (a + ε)) run ∧
      let qs := run.map Done.op; ∃ Z : ℕ, (Z : ℝ) ≤ K * (((dataOn freeW xs qs).length : ℝ) + 1) ^ (1 + ε) ∧ GrowWorstStores E [] xs qs Z

end RangeLIS.PaperText.XGap
