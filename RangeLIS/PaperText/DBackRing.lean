import RangeLIS.PaperText.DBackDefs

/-! # "Every single assignment: copies in the background", 6: the log is a queue, and the tree of the cells

`RingOk cap r l`: the ring `r` in an array of `cap` cells holds the list `l`. A push is right only if there is room: this is the hypothesis `l.length < cap` of `ring_push`; `job_push`
(`DBackJob.lean`) shows that a log of `M+2` cells always has it. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter.Slow

variable {α : Type} [Inhabited α] {cap : ℕ} {r : Ring α} {l : List α}

structure RingOk (cap : ℕ) (r : Ring α) (l : List α) : Prop where
  size : r.a.size = cap
  hd : r.hd < cap
  len : r.len = l.length
  fits : l.length ≤ cap
  get : ∀ i (h : i < l.length), r.a[(r.hd + i) % cap]! = l[i]

theorem ring_ne {hd i j : ℕ} (h1 : i < j) (h2 : j < cap) : (hd + i) % cap ≠ (hd + j) % cap := fun e => by
  have h := Nat.sub_mod_eq_zero_of_mod_eq e.symm
  rw [show hd + j - (hd + i) = j - i by omega, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem ring_push (h : RingOk cap r l) (hl : l.length < cap) (x : α) : RingOk cap (r.push x).val (l ++ [x]) ∧ (r.push x).cost = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨?_, h2, ?_, by simp; omega, fun i hi => ?_⟩, rfl⟩
  · change (r.a.setIfInBounds _ x).size = cap; rw [Array.size_setIfInBounds, h1]
  · change r.len + 1 = _; simp [h3]
  · change (r.a.setIfInBounds ((r.hd + r.len) % r.a.size) x)[(r.hd + i) % cap]! = _
    have p : ∀ j, (r.hd + j) % cap < r.a.size := fun j => by rw [h1]; exact Nat.mod_lt _ (by omega)
    rw [h1, h3]
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne := ring_ne (hd := r.hd) hi hl
      rw [List.getElem_append_left hi, ← h5 i hi]
      have := p i
      simp [this, Ne.symm hne]
    · have := p l.length
      simp [this]

theorem ring_pop_nil (h : RingOk cap r []) : r.pop? = none := by unfold Ring.pop?; rw [ite_eq_left (by rw [h.len]; rfl)]

theorem ring_pop_cons {x : α} (h : RingOk cap r (x :: l)) : ∃ r', r.pop? = some (x, r') ∧ RingOk cap r' l := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [List.length_cons] at h3 h4
  refine ⟨⟨r.a, (r.hd + 1) % r.a.size, r.len - 1⟩, ?_, h1, ?_, by dsimp only; omega, by omega, fun i hi => ?_⟩
  · unfold Ring.pop?; rw [ite_eq_right (by omega)]
    have := h5 0 (by simp)
    rw [add_zero, Nat.mod_eq_of_lt h2] at this
    rw [this]; rfl
  · rw [h1]; exact Nat.mod_lt _ (by omega)
  · have := h5 (i+1) (by simp; omega)
    dsimp only
    rw [h1, Nat.mod_add_mod, show r.hd + 1 + i = r.hd + (i + 1) by ring, this]; rfl

theorem ring_empty {a : Array α} (h : a.size = cap) (h0 : 0 < cap) : RingOk cap ⟨a, 0, 0⟩ [] := ⟨h, h0, rfl, Nat.zero_le _, fun i hi => by simp at hi⟩

/-! ## The tree of the cells -/

variable {c : Par} {A : Arr} {k : ℕ} {row : Row}

/-- **The tree of the cells after preprocessing.** All cells that are read lie in the array. -/
theorem row_init {a : Array (Option ℤ)} (ha : Cells c A a) (hS : 1 ≤ c.S) :
    RowOk c A (k+1) (rowS a (min ((k+1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1)).val ∧
    (rowS a (min ((k+1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1)).cost ≤ 4 * c.M := by
  have M1 : 1 ≤ c.M := Nat.pow_pos hS
  have pw' : 2 ^ rowH c ≤ 2 * c.M := by unfold rowH; rw [pow_succ]; have := Nat.pow_log_le_self 2 (show c.M ≠ 0 by omega); omega
  obtain ⟨h1, h2⟩ := rowS_ok a.toList (min ((k+1) * c.M) c.n + 1) (rowH c) (k * c.M + 1)
  rw [Array.toArray_toList] at h1 h2
  refine ⟨?_, by rw [pow_succ] at h2; omega⟩
  unfold RowOk; rw [Nat.add_sub_cancel]
  refine h1.congr fun i i1 _ => ?_
  unfold cellsOf rowCell
  rw [Array.toArray_toList]
  by_cases h : i ≤ (k+1) * c.M ∧ i ≤ c.n
  · rw [ite_eq_left (by omega), ite_eq_left h, ← ha.2 i (by omega) h.2]
    have : i < a.size := by rw [ha.1]; omega
    simp [this]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- **The tree of the cells after an event** at the position `h` of block `k`. A change makes a new path. -/
theorem row_put (h : RowOk c A k row) {x : ℕ} (hS : 1 ≤ c.S) (hk : 1 ≤ k) (h1 : (k - 1) * c.M < x) (h2 : x ≤ k * c.M) (h3 : x ≤ c.n) (v : Option ℤ) :
    RowOk c (Function.update A x v) k (putS v row (x - ((k - 1) * c.M + 1))).val ∧ (putS v row (x - ((k - 1) * c.M + 1))).cost = Nat.log 2 c.M + 2 := by
  have pw : c.M < 2 ^ rowH c := Nat.lt_pow_succ_log_self (by norm_num) _
  have ek : k * c.M = (k - 1) * c.M + c.M := by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; rw [Nat.add_sub_cancel]; ring
  obtain ⟨u1, u2⟩ := putS_ok v _ row _ (x - ((k - 1) * c.M + 1)) h (by omega)
  refine ⟨?_, u2⟩
  rw [show (k - 1) * c.M + 1 + (x - ((k - 1) * c.M + 1)) = x by omega] at u1
  refine u1.congr fun i _ _ => ?_
  by_cases e : i = x
  · subst e; rw [Function.update_self]; unfold rowCell; rw [ite_eq_left ⟨h2, h3⟩, Function.update_self]
  · rw [Function.update_of_ne e]; unfold rowCell; rw [Function.update_of_ne e]

/-- An event in another block does not change the tree. -/
theorem row_same {A' : Arr} (h : RowOk c A k row) (e : ∀ i, (k - 1) * c.M < i → i ≤ k * c.M → A' i = A i) : RowOk c A' k row :=
  Row.Is.congr h fun i h1 _ => by unfold rowCell; split_ifs with h2; · exact (e i (by omega) h2.1).symm
                                  · rfl

end RangeLIS.PaperText.Cube
