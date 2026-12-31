import RangeLIS.Basic

/-!
# An empty cell as a number: the lemma on `⊥`

`b` (in the text `⊥`) is a number smaller than every value.  "An increasing chain contains at most one `⊥`, so the answer is LIS − 1."

* **`lis_bot`**: in a list of numbers `≥ b` that begins with `b`, a longest increasing chain has one element more than in the part of the list without `b`.
* `lis_front`: **one `b` in front of the whole array**, empty cells written as `b`: the answer is `LIS + 1`.
* `lis_twice`: **ranges**: each cell becomes two, a `b` that never changes and then its value, or `b` if it is empty (`twice`).  A query for whole cells gets `LIS + 1`: the first `b` of the range is always there.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap

/-- Arrays of cells as in `RangeLIS/Spec.lean`: lists of `Option ℤ`.  (`PaperText/ADefs.lean` has another `Arr`.) -/
abbrev Arr := RangeLIS.Arr

theorem lis_bot {b : ℤ} {L : List ℤ} (h : ∀ x ∈ L, b ≤ x) : lis (b :: L) = lis (L.filter fun x => b < x) + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, s1, s2, s3⟩ := exists_lis (b :: L)
    rw [← s3]
    -- a chain without `b`, or the rest of a chain that begins with `b`, lies above `b`
    have above : ∀ t : List ℤ, t.Sublist L → t.Pairwise (· < ·) → (∀ x ∈ t, b < x) → t.length ≤ lis (L.filter fun x => b < x) := fun t t1 t2 t3 => by
      refine le_lis ?_ t2
      have := t1.filter fun x => decide (b < x)
      rwa [List.filter_eq_self.2 fun x hx => decide_eq_true (t3 x hx)] at this
    cases s with
    | nil => exact Nat.zero_le _
    | cons x t =>
      rw [List.pairwise_cons] at s2
      have t1 : t.Sublist L := by
        rcases List.sublist_cons_iff.1 s1 with c | ⟨r, r1, r2⟩
        · exact (List.sublist_cons_self x t).trans c
        · rw [(List.cons.inj r1).2]; exact r2
      have bx : b ≤ x := by
        rcases List.mem_cons.1 (s1.subset List.mem_cons_self) with c | c
        · exact c.ge
        · exact h x c
      have := above t t1 s2.2 fun y hy => bx.trans_lt (s2.1 y hy)
      rw [List.length_cons]; omega
  · obtain ⟨s, s1, s2, s3⟩ := exists_lis (L.filter fun x => b < x)
    rw [← s3]
    refine le_lis (s := b :: s) ((s1.trans List.filter_sublist).cons_cons b) (List.pairwise_cons.2 ⟨fun x hx => ?_, s2⟩)
    exact of_decide_eq_true (List.mem_filter.1 (s1.subset hx)).2

/-- The content of a cell as a number: `b` if it is empty. -/
def low (b : ℤ) (c : Option ℤ) : ℤ := c.getD b

/-- Two cells for each cell. -/
def twice (b : ℤ) : Arr → List ℤ
  | [] => []
  | c :: a => b :: low b c :: twice b a

variable {b : ℤ} {a : Arr}

theorem low_ge (h : ∀ v, some v ∈ a → b < v) : ∀ c ∈ a, b ≤ low b c := by
  intro c hc
  cases c with
  | none => exact le_rfl
  | some v => exact (h v hc).le

/-- Above `b` are the values. -/
theorem filter_low : ∀ {a : Arr}, (∀ v, some v ∈ a → b < v) → (a.map (low b)).filter (fun x => b < x) = vals a
  | [], _ => rfl
  | none :: a, h => by
    have ih := filter_low (a := a) fun v hv => h v (List.mem_cons_of_mem _ hv)
    simpa [low, vals] using ih
  | some v :: a, h => by
    have ih := filter_low (a := a) fun v hv => h v (List.mem_cons_of_mem _ hv)
    have := h v List.mem_cons_self
    simpa [low, vals, this] using ih

theorem filter_twice : ∀ {a : Arr}, (∀ v, some v ∈ a → b < v) → (twice b a).filter (fun x => b < x) = vals a
  | [], _ => rfl
  | none :: a, h => by
    have ih := filter_twice (a := a) fun v hv => h v (List.mem_cons_of_mem _ hv)
    simpa [twice, low, vals] using ih
  | some v :: a, h => by
    have ih := filter_twice (a := a) fun v hv => h v (List.mem_cons_of_mem _ hv)
    have := h v List.mem_cons_self
    simpa [twice, low, vals, this] using ih

theorem twice_ge : ∀ {a : Arr}, (∀ v, some v ∈ a → b < v) → ∀ x ∈ twice b a, b ≤ x
  | [], _, x, hx => by cases hx
  | c :: a, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact low_ge h c List.mem_cons_self
      · exact twice_ge (fun v hv => h v (List.mem_cons_of_mem _ hv)) x hx

theorem length_twice (b : ℤ) : ∀ a : Arr, (twice b a).length = 2 * a.length
  | [] => rfl
  | c :: a => by rw [twice, List.length_cons, List.length_cons, length_twice b a, List.length_cons]; omega

theorem take_twice (b : ℤ) : ∀ (a : Arr) (k : ℕ), (twice b a).take (2 * k) = twice b (a.take k)
  | [], k => by simp [twice]
  | c :: a, 0 => by simp [twice]
  | c :: a, k + 1 => by rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, twice, List.take_succ_cons, List.take_succ_cons, take_twice b a k, List.take_succ_cons, twice]

theorem drop_twice (b : ℤ) : ∀ (a : Arr) (k : ℕ), (twice b a).drop (2 * k) = twice b (a.drop k)
  | [], k => by simp [twice]
  | c :: a, 0 => rfl
  | c :: a, k + 1 => by rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, twice, List.drop_succ_cons, List.drop_succ_cons, drop_twice b a k, List.drop_succ_cons]

/-- An assignment to a cell is one assignment to the second of its two cells. -/
theorem set_twice (b : ℤ) : ∀ (a : Arr) (p : ℕ) (c : Option ℤ), (twice b a).set (2 * p + 1) (low b c) = twice b (a.set p c)
  | [], p, c => by simp [twice]
  | d :: a, 0, c => rfl
  | d :: a, p + 1, c => by rw [show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by omega, twice, List.set_cons_succ, List.set_cons_succ, set_twice b a p c, List.set_cons_succ, twice]

/-- **One `b` in front of the whole array.** -/
theorem lis_front (h : ∀ v, some v ∈ a → b < v) : lis (b :: a.map (low b)) = lis (vals a) + 1 := by
  rw [lis_bot fun x hx => ?_, filter_low h]
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact low_ge h c hc

/-- **Ranges.** -/
theorem lis_twice (h : ∀ v, some v ∈ a → b < v) {l r : ℕ} (hl : l ≤ r) (hr : r < a.length) :
    rangeLis ((twice b a).map some) (2 * l) (2 * r + 1) = rangeLis a l r + 1 := by
  have e : vals (seg ((twice b a).map some) (2 * l) (2 * r + 1 + 1)) = twice b (seg a l (r + 1)) := by
    rw [seg, ← List.map_take, ← List.map_drop, vals, List.filterMap_map]
    change List.filterMap some _ = _
    rw [List.filterMap_some, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, take_twice, drop_twice, seg]
  have h' : ∀ v, some v ∈ seg a l (r + 1) → b < v := fun v hv => h v (List.mem_of_mem_take (List.mem_of_mem_drop hv))
  have len : (seg a l (r + 1)).length = r + 1 - l := by rw [seg, List.length_drop, List.length_take]; omega
  rw [rangeLis, rangeLis, e]
  rw [← filter_twice h']
  cases k : seg a l (r + 1) with
  | nil => rw [k, List.length_nil] at len; omega
  | cons c s =>
    rw [k] at h'
    have g := twice_ge h'
    rw [twice] at g ⊢
    rw [lis_bot fun x hx => g x (List.mem_cons_of_mem _ hx)]
    simp

-- 3, empty, 5: the answers are 2 + 1 for all three cells, and 0 + 1 for the empty one
example : rangeLis ((twice (-1) [some 3, none, some 5]).map some) 0 5 = 3 ∧ rangeLis ((twice (-1) [some 3, none, some 5]).map some) 2 3 = 1 := by decide

end RangeLIS.PaperText.XGap
