module

public import RangeLIS.LowerWhole.TapesError

/-!
# Online majority over three truncated runs

The state of each copy follows its own tape. An individual timeout does not suspend
the remaining copies. The extra charge is one per request, including preprocessing.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

def Votes (x y z t : Result) (n : ℕ) : Prop :=
  (∀ j : ℕ, t.1[j]? = majority3 x.1[j]? y.1[j]? z.1[j]?) ∧
  t.2 = x.2 + y.2 + z.2 + n

theorem maj_some (x y z : ℕ) :
    some (majority3 x y z) = majority3 (some x) (some y) (some z) := by
  by_cases h : x = y <;> simp [majority3, h]

namespace Machine

variable (D : Machine) (automatic : Bool)

theorem play_three : ∀ (ops : List WOp) (x y z : D.Live),
    Votes (play D.next automatic x ops) (play D.next automatic y ops) (play D.next automatic z ops)
      (play D.ask3 automatic (x, y, z) ops) ops.length
  | [], _, _, _ => ⟨fun _ => rfl, rfl⟩
  | o :: os, x, y, z => by
    obtain ⟨e, c⟩ := play_three os (D.next x o).1.2 (D.next y o).1.2 (D.next z o).1.2
    simp only [Votes, play, ask3, vote3, List.length_cons]
    refine ⟨?_, by omega⟩
    cases h : emits automatic o with
    | false => exact e
    | true =>
      intro j
      cases j with
      | zero => exact maj_some _ _ _
      | succ j => exact e j

theorem trace_three (K : ℕ) (a : List ℤ) (ops : List WOp) {m : ℕ} (w : Three (Bits m)) :
    let f := fun u => D.trace K a automatic ops (List.ofFn u)
    Votes (f w.1) (f w.2.1) (f w.2.2) (D.trace3 K a automatic ops w) (ops.length + 1) := by
  let s := fun u : Bits m => (D.simulate (D.start K a) (List.ofFn u)).1.2
  obtain ⟨e, c⟩ := D.play_three automatic ops (s w.1) (s w.2.1) (s w.2.2)
  dsimp only [s] at c
  simp only [trace, trace3, Votes, run, open3, vote3]
  exact ⟨e, by omega⟩

end Machine

open Counting

theorem avg_three {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    ex (fun w : Three α => f w.1 + f w.2.1 + f w.2.2 + c) = 3 * ex f + c := by
  have e₂ : ex (fun w : Three α => f w.2.1) = ex f :=
    (avg_last (α := α) (fun u : α × α => f u.1)).trans (avg_first f)
  have e₃ : ex (fun w : Three α => f w.2.2) = ex f :=
    (avg_last (α := α) (fun u : α × α => f u.2)).trans (avg_last f)
  rw [avg_add, avg_add, avg_add, avg_const, avg_first, e₂, e₃]
  ring

namespace Machine

variable {D : Machine} {K : ℕ} {a : List ℤ} {automatic : Bool} {ops : List WOp}
  {out : List ℕ} {E : ℝ}

/-- The expectation includes late runs and wrong answers. -/
theorem cost_three (he : Expected (D.trace K a automatic ops) E) (m : ℕ) :
    ex (fun w : Three (Bits m) => ((D.trace3 K a automatic ops w).2 : ℝ)) ≤
      3 * E + (ops.length + 1 : ℝ) := by
  let f := fun u : Bits m => ((D.trace K a automatic ops (List.ofFn u)).2 : ℝ)
  let c := (ops.length + 1 : ℝ)
  have e : (fun w : Three (Bits m) => ((D.trace3 K a automatic ops w).2 : ℝ)) =
      (fun w => f w.1 + f w.2.1 + f w.2.2 + c) := by
    funext w
    rw [(D.trace_three automatic K a ops w).2]
    simp only [f, c, Nat.cast_add, Nat.cast_one]
  rw [e, avg_three]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (he m) (by norm_num : (0 : ℝ) ≤ 3)) c

theorem correct_three (hc : Answers (D.trace K a automatic ops) out)
    (he : Expected (D.trace K a automatic ops) E) {W d h : ℕ}
    (ht : E ≤ ((W * (h + 1) ^ d : ℕ) : ℝ)) (j : ℕ) (hj : j < out.length) :
    2 / 3 ≤ pr (fun w : Coin W d h => (D.trace3 K a automatic ops w).1[j]? = some out[j]) := by
  have hb : 24 * E ≤ ((24 * (W * (h + 1) ^ d) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have hs := single_error (D.consistent _ _ _ _) hc he j hj hb
  have hm := Tapes.majority_error
    (fun w : Bits (fuel W d h) => (D.trace K a automatic ops (List.ofFn w)).1[j]?) _ hs
  have hbad : pr (fun w : Coin W d h => ¬(D.trace3 K a automatic ops w).1[j]? = some out[j]) ≤
      81 / 256 := by
    refine (Counting.mono ?_).trans hm
    intro w hw
    rwa [(D.trace_three automatic K a ops w).1 j] at hw
  rw [Counting.compl] at hbad
  linarith

end Machine

end Tapes
end RangeLIS.Lower.Whole
