module

public import RangeLIS.LowerWhole.Band.Product

/-!
# Whole-array lower bound, combinatorial core 15: differences between arrays

`Patch xs ys k`: the lists have the same length and differ in at most `k` places. `Patch.trace`:
then `k` point assignments lead from one to the other. `len_ints`, `len_flat`: lengths of the
generated lists.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

inductive Patch : List ℤ → List ℤ → ℤ → Prop
  | nil {k} : 0 ≤ k → Patch [] [] k
  | keep {xs ys k} (x) : Patch xs ys k → Patch (x::xs) (x::ys) k
  | edit {xs ys k} (x y) : Patch xs ys k → Patch (x::xs) (y::ys) (k+1)

namespace Patch
variable {xs ys zs ws : List ℤ} {k l : ℤ} {α : Type}

theorem weaken (h : Patch xs ys k) (hle : k ≤ l) : Patch xs ys l := by
  induction h generalizing l with
  | nil h => exact .nil (by omega)
  | keep x _ ih => exact .keep x (ih hle)
  | edit x y _ ih =>
    rw [show l = l-1+1 by omega]
    exact .edit x y (ih (by omega))

theorem same (xs : List ℤ) : Patch xs xs 0 := by
  induction xs with
  | nil => exact .nil le_rfl
  | cons a xs ih => exact .keep a ih

theorem append (h : Patch xs ys k) (h' : Patch zs ws l) :
    Patch (xs++zs) (ys++ws) (k+l) := by
  induction h with
  | nil h => exact h'.weaken (by omega)
  | keep x _ ih => exact .keep x ih
  | @edit _ _ k x y _ ih =>
    rw [show k+1+l = k+l+1 by omega]
    exact .edit x y ih

theorem flat {f g : α → List ℤ} {us : List α}
    (h : ∀ u ∈ us, Patch (f u) (g u) k) :
    Patch (us.flatMap f) (us.flatMap g) (us.length*k) := by
  induction us with
  | nil => simp only [List.flatMap_nil,List.length_nil]; exact .nil (by simp)
  | cons a us ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_cons,
      Int.natCast_succ, Int.add_mul, Int.one_mul, add_comm]
    exact (h a (by simp)).append (ih (fun u hu => h u (by simp [hu])))

theorem mapped (f g : α → ℤ) (us : List α) :
    Patch (us.map f) (us.map g) us.length := by
  induction us with
  | nil => exact .nil le_rfl
  | cons a us ih =>
    rw [List.length_cons, Int.natCast_succ]
    exact .edit _ _ ih

theorem charged (f g : α → ℤ) (c : α → Bool) (us : List α)
    (e : ∀ u, ¬c u → f u = g u) :
    Patch (us.map f) (us.map g) (us.filter c).length := by
  induction us with
  | nil => exact .nil le_rfl
  | cons a us ih =>
    rw [List.filter_cons, List.map_cons, List.map_cons]
    split
    · rw [List.length_cons, Int.natCast_succ]
      exact .edit _ _ ih
    next h =>
      rw [e a h]
      exact .keep _ ih

end Patch

theorem len_ints {u v : ℤ} (h : u ≤ v + 1) : ((ints u v).length : ℤ) = v-u+1 := by
  simp only [ints, List.length_map, List.length_range]; omega

theorem len_pos {v : ℤ} (h : 0 ≤ v) : ((ints 1 v).length : ℤ) = v := by
  have hh := len_ints (show 1 ≤ v+1 by omega)
  omega

theorem len_flat {α β : Type} {us : List α} {f : α → List β} {k : ℤ}
    (h : ∀ u ∈ us, ((f u).length : ℤ) ≤ k) :
    ((us.flatMap f).length : ℤ) ≤ us.length*k := by
  induction us with
  | nil => simp
  | cons a us ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Int.natCast_succ,
      Int.natCast_add, Int.add_mul, Int.one_mul]
    have := ih (fun u hu => h u (by simp [hu]))
    have := h a (by simp)
    omega

end RangeLIS.Lower.Whole
