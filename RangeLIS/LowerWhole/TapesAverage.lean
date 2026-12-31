module

public import RangeLIS.LowerWhole.TapesPrefix
public import RangeLIS.LowerWhole.MasksVotes

/-!
# Averaging over prefixes of independent fair bits

A prefix of length `m + n` can be split into two independent prefixes. The corresponding
one-bit decomposition will also be used for a geometric waiting time.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

open Counting

section

variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_equiv (e : α ≃ β) (f : β → ℝ) : ex f = ex (fun x => f (e x)) := by
  rw [ex, ex, e.sum_comp f, Fintype.card_congr e]

theorem prob_equiv (e : α ≃ β) (p : β → Prop) : pr p = pr (fun x => p (e x)) := by
  classical
  rw [← avg_indicator, ← avg_indicator]
  exact avg_equiv e (fun x => if p x then 1 else 0)

theorem avg_prod (f : α × β → ℝ) : ex f = ex (fun x => ex (fun y => f (x, y))) := by
  rw [ex, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card α : ℝ), ← div_div, sum_div]
  rfl

theorem avg_add (f g : α → ℝ) :
    ex (fun x => f x + g x) = ex f + ex g := by rw [ex, ex, ex, sum_add_distrib, add_div]

theorem avg_branch [Nonempty α] (p : α → Prop) [DecidablePred p] (x y : ℝ) :
    ex (fun a => if p a then x else y) = pr p * x + (1 - pr p) * y := by
  have he : (fun a => if p a then x else y) =
      fun a => (if p a then 1 else 0) * (x - y) + y := by
    funext a
    split <;> ring
  rw [he, avg_add, avg_const, ← avg_indicator, ex, ex, ← sum_mul]
  ring

theorem avg_first [Nonempty β] (f : α → ℝ) :
    ex (fun w : α × β => f w.1) = ex f := by simp only [avg_prod (α := α) (β := β), avg_const]

theorem prob_first [Nonempty β] (p : α → Prop) : pr (fun w : α × β => p w.1) = pr p := by
  classical
  rw [← avg_indicator, ← avg_indicator]
  exact avg_first (fun x => if p x then 1 else 0)

theorem avg_last [Nonempty α] (f : β → ℝ) :
    ex (fun w : α × β => f w.2) = ex f := by
  rw [avg_prod]
  exact avg_const (ex f)

end

theorem avg_split (f : List Bool → ℝ) (m n : ℕ) :
    ex (fun w : Bits (m + n) => f (List.ofFn w)) =
      ex (fun w : Bits m × Bits n => f (List.ofFn w.1 ++ List.ofFn w.2)) := by
  rw [avg_equiv (Fin.appendEquiv m n)]
  simp [List.ofFn_add]

theorem prob_split (p : List Bool → Prop) (m n : ℕ) :
    pr (fun w : Bits (m + n) => p (List.ofFn w)) =
      pr (fun w : Bits m × Bits n => p (List.ofFn w.1 ++ List.ofFn w.2)) := by
  rw [prob_equiv (Fin.appendEquiv m n)]
  simp [List.ofFn_add]

theorem avg_cons (f : List Bool → ℝ) (m : ℕ) :
    ex (fun w : Bits (m + 1) => f (List.ofFn w)) =
      (ex (fun w : Bits m => f (true :: List.ofFn w)) +
        ex (fun w : Bits m => f (false :: List.ofFn w))) / 2 := by
  rw [avg_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)), avg_prod, ex,
    Fintype.sum_bool, Fintype.card_bool]
  simp [List.ofFn_succ]

end Tapes
end RangeLIS.Lower.Whole
