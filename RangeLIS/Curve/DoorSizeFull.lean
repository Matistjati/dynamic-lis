import RangeLIS.Curve.DoorSizeCurve
import RangeLIS.Curve.DoorSizeRootAll
import RangeLIS.Curve.DoorSizeIP

/-!
# The size of the stored numbers, part 25: THE THEOREM

**Paper:** `sec:formal`, "The size of the numbers".

**`curve_sized`**, for the program `theStep`; no hypothesis: there is **one choice of the constants for which both hold**, the bounds of `CurveText` and the bounds for the sizes.  (`curve_text` hides its constants behind an `∃`, so this is not a statement about "the constants of `curve_text`".)  For `n ≥ n₀` and an exponent `e` that depends only on `a, ε, B`:

1. **For every outcome of the random bits**, after `t` operations, for every `t`: all numbers of the file and of the frame, without the group (that is 2), are at most `(n+t+2)^e` (`FrameIn`).
2. **With probability at least `1 - n^(-B)`**, for `t ≤ n^B`: all answers of the first `t` operations are right, **and** after each `s ≤ t` of them there is an outermost group, and its numbers and those of **all groups inside of it, at every height**, are at most `(n+s+2)^e` (`RootAll`).

| covered in 2, for every group | predicate |
|---|---|
| parameters, clock, logs, base of each generation, dates | `GroupIn` |
| small cells: tables, logs, trees of points, layers, terms, the transfer at the birth, the numbers of the solvers of T3 | `smallStIn`, `smallIn` |
| small cells: every version of the terms and of the selectors, the changes of the last event | `SmallVersIn` (`small_vers_in`) |
| large high cells | `HighIn` |
| large low crossings, openings, direct data | `LowIn`, `OpensIn`, `VersIn`, `BlockIn` |
| searches, with all versions | `FindIn` |

**NOT in the theorem:**
* the values of the array (they are the user's);
* **lengths of lists and arrays**: they are bounded only in some places (for example lists of changes, breakpoints, pivots, pending maps), and in general not here;
* **numbers held by functions in the state**: a predicate cannot see them.  They are: `lo`, `hi`, `ask` of a solver of T3 (`Fixed`); the functions of a `Pass.Nest` outside of its rows (its fields and the values in its rows are covered); `_a` of `Low.Plain` and `_a`, `_c`, `_h` of `Low.Layered`; `pick`, `base` of a `Birth` and `pick`, `a` of a `FlatVer` in the searches;
* numbers during one operation: the theorem speaks of the states between operations only;
* the groups on a tape that is not good (probability at most `n^(-B)`), and after `n^B` operations;
* `n < n₀`: there the state is the array alone.

Test that the predicates see the numbers: `DoorSizeHoles.lean`, `KSizeHighHoles.lean`, `KSizeFindHoleTest.lean` in `Tests/Curve`: for some numbers of each kind, a state with `10^100` at that place does not satisfy the predicate.

`curve_sized_with`: the same for any predicates `IP` that have the five statements `PartsIn`.  `curve_sized_root` (`DoorSizeCurve.lean`): only the outermost group, without its large cells, openings, searches and versions.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind RangeLIS.Curve.Top
open RangeLIS.Curve.Ind.Comp (theStep)

/-- There is a group, and all numbers of it and of all groups inside, as far as `IP` looks at them, are at most `M`. -/
def LiveAll (IP : ℕ → InnerIn) : LiveProp := fun P b n M F => ∃ s, F.live = some s ∧ RootAll (IP b) P b n (M : ℤ) s

theorem live_all {IP : ℕ → InnerIn} (H : ∀ b, 1 ≤ b → PartsIn b (IP b)) : GoodLive (LiveAll IP) := fun b hb => by
  obtain ⟨b₁, e₀, h⟩ := root_all hb (H b hb)
  refine ⟨b₁, fun i => (i + 10) * e₀, fun P n s i e cap F hF hE g hd he => ?_⟩
  obtain ⟨W, D, m, rfl, hW, hχ, hk, hE1, T⟩ := g
  rw [T.date] at hd
  obtain ⟨y, qy⟩ : ∃ y, y = W.n + s + 2 := ⟨_, rfl⟩
  rw [← qy] at hd ⊢
  have y2 : 2 ≤ y := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → y ^ i ≤ y ^ j := fun h => Nat.pow_le_pow_right (by omega) h
  have e1 : (D / cap.E + 1) * cap.E ≤ D + cap.E := by rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have twice : y ^ i + y ^ 9 ≤ y ^ (i + 10) := by
    have a : y ^ i ≤ y ^ (i + 9) := up (by omega)
    have c : y ^ 9 ≤ y ^ (i + 9) := up (by omega)
    calc y ^ i + y ^ 9 ≤ y ^ (i + 9) * 2 := by omega
      _ ≤ y ^ (i + 9) * y := Nat.mul_le_mul_left _ y2
      _ = _ := by ring
  have n9 : (W.n + 2) ^ 9 ≤ y ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have n13 : 13 * W.n + 2 ≤ y ^ 9 := by
    have : 2 ^ 8 ≤ y ^ 8 := Nat.pow_le_pow_left y2 8
    calc 13 * W.n + 2 ≤ 2 ^ 8 * y := by omega
      _ ≤ y ^ 8 * y := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  refine ⟨_, T.live, h P W cap.E (D / cap.E) (D % cap.E) hF hW hχ hk (Nat.mod_lt _ hE1).le hE ((y ^ (i + 10) : ℕ) : ℤ) _ (by exact_mod_cast n9.trans (by omega))
    (by exact_mod_cast (by omega : 12 * W.n + (D / cap.E + 1) * cap.E + 2 ≤ y ^ (i + 10))) ?_⟩
  rw [← Nat.cast_pow, ← pow_mul]
  exact_mod_cast up he

/-- **`curve_sized`, for any predicates `IP`** that have the five statements `PartsIn`.  What is covered and what is not: see the head of this file. -/
theorem curve_sized_with {IP : ℕ → InnerIn} (H : ∀ b, 1 ≤ b → PartsIn b (IP b)) : ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ e : ℕ), ∀ n : ℕ, 2 ≤ n →
    ((tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (wholeText theStep P b c k C a ε n₀ n).S (wholeText theStep P b c k C a ε n₀ n).stored B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) ∧
    (n₀ ≤ n → (wholeText theStep P b c k C a ε n₀ n).S = curveText theStep P b c k C a ε n ∧ SizeBoundsOf (LiveAll IP) P b n (capsOf P c k C a ε n) B e) :=
  curve_sized_of (live_all H)

/-- **THE SIZE OF THE STORED NUMBERS**, for the program `theStep` and the constants of the theorem for the whole curve; no hypothesis.  What is covered and what is not: see the head of this file. -/
theorem curve_sized : ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ e : ℕ), ∀ n : ℕ, 2 ≤ n →
    ((tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (wholeText theStep P b c k C a ε n₀ n).S (wholeText theStep P b c k C a ε n₀ n).stored B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) ∧
    (n₀ ≤ n → (wholeText theStep P b c k C a ε n₀ n).S = curveText theStep P b c k C a ε n ∧ SizeBoundsOf (LiveAll fun _ => allIn) P b n (capsOf P c k C a ε n) B e) :=
  curve_sized_with fun b _ => parts_in b

end RangeLIS.Curve.Size
