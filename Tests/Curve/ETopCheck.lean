import RangeLIS.Curve.ETopSmall

/-!
# Not in the library: the final statement is not empty

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

* `right_forced`: a structure with `CurveBounds` gives on some tape the answer 2 for the array `1, 2, …`; so its answers are not all 0 or 1.
* **`zero_fails`**: the program that always answers 0 does not satisfy `CurveBounds`, for any bounds and any tape length.
* `ops`: a history that is fixed in advance, with an assignment between two reports, is an adversary; the right answers are 3 and then 2, and `scratch` gives them.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top.Check

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes card_tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Op Adversary AllRight arr lisT)
open RangeLIS.PaperText.Below.Trade (Stored)

theorem tapes_nonempty (nb : ℕ) : (tapes nb).Nonempty := Finset.card_pos.1 (by rw [card_tapes]; positivity)

/-- What is true on no tape has probability 0. -/
theorem prob_none {Ω : Type} (space : Finset Ω) {p : Ω → Prop} (h : ∀ ω ∈ space, ¬ p ω) : prob space p = 0 := by
  classical
  unfold prob
  rw [Finset.filter_false_of_mem h]; simp

theorem below_one {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 1 ≤ B) : 0 < 1 - (n : ℝ) ^ (-B) := by
  have : (n : ℝ) ^ (-B) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by linarith)
  linarith

theorem one_op {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 1 ≤ B) : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ B := by
  rw [Nat.cast_one]; exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)

/-- "always ask for the first two" -/
def two : Adversary := fun _ => .report 1 2

variable {S : Service (List Bool)} {St : Stored} {B D X U V : ℝ} {nb n : ℕ}

/-- **Right answers are forced**: on some tape the first answer is 2. -/
theorem right_forced (hn : 2 ≤ n) (hB : 1 ≤ B) (h : CurveBounds S St B D nb n X U V) : ∃ w ∈ tapes nb, (S.ask (S.start w (arr n fun i => (i : ℤ))).val 0 1).val = 2 := by
  by_contra no
  push Not at no
  have k := (h (fun i => (i : ℤ)) two fun _ => ⟨le_rfl, by norm_num, hn⟩).1 1 (one_op hn hB)
  rw [prob_none _ fun w hw R => ?_] at k
  · have := below_one hn hB; linarith
  · have r := R _ List.mem_cons_self 1 2 rfl
    have l : lisT (fun i => (i : ℤ)) 1 2 = 2 := by decide
    exact no w hw ((Option.some.inj r).trans l)

/-- The program that always answers 0. -/
def zero : Service (List Bool) := ⟨Unit, fun _ _ => return (), fun _ _ _ => return (), fun _ _ _ => return 0⟩

/-- **It does not satisfy the statement**, whatever the bounds are. -/
theorem zero_fails (hn : 2 ≤ n) (hB : 1 ≤ B) : ¬ CurveBounds zero St B D nb n X U V := fun h => by
  obtain ⟨w, -, e⟩ := right_forced hn hB h
  exact absurd (show (0 : ℕ) = 2 from e) (by norm_num)

/-! ### A fixed history -/

def ops : List Op := [.report 1 3, .assign 2 0, .report 1 3]
def fixed : Adversary := fun seen => ops.getD seen.length (.report 1 1)

theorem fixed_in (seen : List (Option ℕ)) : (fixed seen).In 3 := by
  unfold fixed ops
  match seen.length with
  | 0 => exact ⟨le_rfl, by norm_num, le_rfl⟩
  | 1 => exact ⟨by norm_num, by norm_num⟩
  | 2 => exact ⟨le_rfl, by norm_num, le_rfl⟩
  | _ + 3 => exact ⟨le_rfl, le_rfl, by norm_num⟩

/-- The right answers: 3 for `1, 2, 3`, then 2 for `1, 0, 3`. -/
example : lisT (fun i => (i : ℤ)) 1 3 = 3 ∧ lisT (Function.update (fun i => (i : ℤ)) 2 0) 1 3 = 2 := by decide

example : AllRight (PaperText.E.play scratch fixed 3 (arr 3 fun i => (i : ℤ)).toArray (fun i => (i : ℤ)) []) := (scratch_play (by norm_num) fixed_in 3 _ _).1

-- answers and steps of `scratch`: 3, done, 2
#eval (PaperText.E.play scratch fixed 3 (arr 3 fun i => (i : ℤ)).toArray (fun i => (i : ℤ)) []).map fun e => (e.ans, e.steps)

end RangeLIS.Curve.Top.Check

#print axioms RangeLIS.Curve.Top.Check.zero_fails
#print axioms RangeLIS.Curve.Top.Check.right_forced
