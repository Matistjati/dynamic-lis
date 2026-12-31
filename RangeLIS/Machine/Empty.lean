import RangeLIS.Machine.Problem

/-!
# Empty cells cost nothing: two reductions

`CubeSpace` has no assignment that empties a cell, and `BelowHalf` has no empty cells at all; so the second and third statement exclude them. This loses
nothing: let `b` be smaller than all values, and write `b` for "empty".
* `lis_full`: with one more `b` in front, the LIS of the whole array is one more than that of the array with empty cells.
* `answer_full`: with a `b` in front of **every** cell (so `2 n` cells), the answer to `(2 l, 2 r + 1)` is one more than the answer to `(l, r)`.
* `update_full`, `update_double`: an assignment is one assignment there.
So programs for arrays without empty cells give programs with them, with the same bounds up to constants. (These programs are not written here.)
-/

set_option autoImplicit false

namespace RangeLIS.Final

/-- A cell without a value gets the value `b`. -/
def fill (b : ℤ) (A : List (Option ℤ)) : List (Option ℤ) := A.map fun c => some (c.getD b)

/-- `b` in front of every cell. -/
def double (b : ℤ) (A : List (Option ℤ)) : List (Option ℤ) := A.flatMap fun c => [some b, some (c.getD b)]

/-- A list that begins with its least number `b`: this number gives one more. -/
theorem lis_floor {b : ℤ} {W V : List ℤ} (ge : ∀ x ∈ W, b ≤ x) (e : W.filter (b < ·) = V) : RangeLIS.lis (b :: W) = RangeLIS.lis V + 1 := by
  apply le_antisymm
  · obtain ⟨l, s, inc, len⟩ := RangeLIS.exists_lis (b :: W)
    have s' : (l.filter (b < ·)).Sublist V := by
      have := s.filter (b < ·)
      rwa [List.filter_cons_of_neg (by simp), e] at this
    have := RangeLIS.le_lis s' (inc.sublist List.filter_sublist)
    -- only the first number of `l` can be `b`
    have : l.length ≤ (l.filter (b < ·)).length + 1 := by
      cases l with
      | nil => simp
      | cons x l =>
        have hx : b ≤ x := by
          rcases List.mem_cons.1 (s.subset List.mem_cons_self) with h | h
          · exact h.ge
          · exact ge x h
        have all : l.filter (b < ·) = l := List.filter_eq_self.2 fun y hy => by
          have := (List.pairwise_cons.1 inc).1 y hy
          simp; omega
        have : l.length ≤ ((x :: l).filter (b < ·)).length := by
          rw [← all, List.filter_cons]; split_ifs <;> simp
        simp only [List.length_cons]; omega
    omega
  · obtain ⟨l, s, inc, len⟩ := RangeLIS.exists_lis V
    rw [← len]
    have big : ∀ x ∈ l, b < x := fun x hx => by
      have := s.subset hx
      rw [← e] at this
      simpa using (List.mem_filter.1 this).2
    have s' : (b :: l).Sublist (b :: W) := (s.trans (e ▸ List.filter_sublist)).cons_cons b
    exact RangeLIS.le_lis s' (List.pairwise_cons.2 ⟨big, inc⟩)

theorem vals_fill (b : ℤ) (A : List (Option ℤ)) : RangeLIS.vals (fill b A) = A.map (·.getD b) := by
  simp [RangeLIS.vals, fill, List.filterMap_map]

theorem filter_fill {b : ℤ} : ∀ {A : List (Option ℤ)}, (∀ y, some y ∈ A → b < y) → (A.map (·.getD b)).filter (b < ·) = RangeLIS.vals A
  | [], _ => rfl
  | none :: A, h => by
    have := filter_fill fun y m => h y (List.mem_cons_of_mem _ m)
    simpa [RangeLIS.vals] using this
  | some y :: A, h => by
    have := filter_fill fun y m => h y (List.mem_cons_of_mem _ m)
    have hy := h y List.mem_cons_self
    simpa [RangeLIS.vals, List.filter_cons, hy] using this

theorem ge_fill {b : ℤ} {A : List (Option ℤ)} (h : ∀ y, some y ∈ A → b < y) : ∀ x ∈ A.map (·.getD b), b ≤ x := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  cases c with
  | none => exact le_rfl
  | some y => exact (h y hc).le

/-- **The whole array.** -/
theorem lis_full {b : ℤ} {A : List (Option ℤ)} (h : ∀ y, some y ∈ A → b < y) : lis (some b :: fill b A) = lis A + 1 := by
  rw [lis_eq, lis_eq]
  have : RangeLIS.vals (some b :: fill b A) = b :: A.map (·.getD b) := by rw [← vals_fill]; rfl
  rw [this]
  exact lis_floor (ge_fill h) (filter_fill h)

theorem update_full (b : ℤ) (A : List (Option ℤ)) (x : ℕ) (v : Option ℤ) :
    some b :: fill b (update A (.assign x v)) = update (some b :: fill b A) (.assign (x + 1) (some (v.getD b))) := by
  simp [update, fill, List.map_set]

/-! ### Ranges -/

theorem lis_double {b : ℤ} {A : List (Option ℤ)} (ne : A ≠ []) (h : ∀ y, some y ∈ A → b < y) : lis (double b A) = lis A + 1 := by
  obtain ⟨c, A, rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [lis_eq, lis_eq]
  have vals : ∀ A : List (Option ℤ), RangeLIS.vals (double b A) = A.flatMap fun c => [b, c.getD b] := fun A => by
    induction A with
    | nil => rfl
    | cons c A ih => simpa [RangeLIS.vals, double] using ih
  have filt : ∀ A : List (Option ℤ), (A.flatMap fun c => [b, c.getD b]).filter (b < ·) = (A.map (·.getD b)).filter (b < ·) := fun A => by
    induction A with
    | nil => rfl
    | cons c A ih => simp [List.filter_cons, ih]
  have e : RangeLIS.vals (double b (c :: A)) = b :: c.getD b :: A.flatMap fun c => [b, c.getD b] := by rw [vals]; rfl
  rw [e]
  refine lis_floor (fun x hx => ?_) ?_
  · have ge := ge_fill h
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | ⟨d, hd, rfl | rfl⟩
    · exact ge _ (by simp)
    · exact le_rfl
    · exact ge _ (List.mem_map.2 ⟨d, List.mem_cons_of_mem _ hd, rfl⟩)
  · rw [← filter_fill h, List.map_cons, List.filter_cons, List.filter_cons, filt]

theorem double_take (b : ℤ) : ∀ (k : ℕ) (A : List (Option ℤ)), (double b A).take (2 * k) = double b (A.take k)
  | 0, A => by simp [double]
  | k + 1, [] => by simp [double]
  | k + 1, c :: A => by
    have := double_take b k A
    simp only [double, List.flatMap_cons, List.take_succ_cons] at this ⊢
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simpa using this

theorem double_drop (b : ℤ) : ∀ (k : ℕ) (A : List (Option ℤ)), (double b A).drop (2 * k) = double b (A.drop k)
  | 0, A => by simp
  | k + 1, [] => by simp [double]
  | k + 1, c :: A => by
    have := double_drop b k A
    simp only [double, List.flatMap_cons, List.drop_succ_cons] at this ⊢
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simpa using this

/-- **A range**, for `l ≤ r < n` (for `l > r` the answer is `0`). -/
theorem answer_full {b : ℤ} {A : List (Option ℤ)} (h : ∀ y, some y ∈ A → b < y) {l r : ℕ} (lr : l ≤ r) (hr : r < A.length) :
    answer (double b A) (.query (2 * l) (2 * r + 1)) = answer A (.query l r) + 1 := by
  change lis (((double b A).take (2 * (r + 1))).drop (2 * l)) = lis ((A.take (r + 1)).drop l) + 1
  rw [double_take, double_drop]
  refine lis_double (fun e => ?_) fun y m => h y (List.mem_of_mem_take (List.mem_of_mem_drop m))
  have := congrArg List.length e
  simp at this; omega

theorem update_double (b : ℤ) : ∀ (A : List (Option ℤ)) (x : ℕ) (v : Option ℤ),
    double b (update A (.assign x v)) = update (double b A) (.assign (2 * x + 1) (some (v.getD b)))
  | [], x, v => by simp [update, double]
  | c :: A, 0, v => by simp [update, double]
  | c :: A, x + 1, v => by
    have := update_double b A x v
    simp only [update, double, List.set_cons_succ, List.flatMap_cons] at this ⊢
    rw [this, show 2 * (x + 1) + 1 = 2 * x + 1 + 1 + 1 by ring]
    simp

end RangeLIS.Final
